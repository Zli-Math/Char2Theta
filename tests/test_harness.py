"""Public CLI integration tests using a real Lean project, never the mathematical sources."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest


PROJECT = Path(__file__).resolve().parents[1]
SOURCE = """import Lean
-- 中文与 Unicode 偏移验证：α μ
namespace Char2Theta
def anchor : Nat := 2
theorem target : True := by
  trivial
theorem relation : anchor = 2 := by
  rfl
end Char2Theta
"""


class HarnessIntegration(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.temp = tempfile.TemporaryDirectory(prefix="char2theta-harness-tests-")
        cls.base = Path(cls.temp.name)
        cls.root = cls.base / "candidate"
        cls.state = cls.base / "trusted"
        for rel in ("Char2Theta", "scripts", "harness", "docs"):
            (cls.root / rel).mkdir(parents=True, exist_ok=True)
        cls.file = cls.root / "Char2Theta/Basic.lean"
        cls.file.write_text(SOURCE)
        (cls.root / "Char2Theta.lean").write_text("import Char2Theta.Basic\n")
        (cls.root / "docs/Char2Theta.pdf").write_bytes(b"fixture source: anchor equals two")
        (cls.root / "harness/SourceContracts.lean").write_text(
            "import Char2Theta\nexample : Char2Theta.anchor = 2 := rfl\n")
        shutil.copy2(PROJECT / "lean-toolchain", cls.root / "lean-toolchain")
        shutil.copy2(PROJECT / "Audit.lean", cls.root / "Audit.lean")
        shutil.copy2(PROJECT / "harness/Inspect.lean", cls.root / "harness/Inspect.lean")
        shutil.copy2(PROJECT / "scripts/harness.py", cls.root / "scripts/harness.py")
        (cls.root / "lakefile.toml").write_text(
            'name = "Char2Theta"\nversion = "0.1.0"\ndefaultTargets = ["Char2Theta"]\n'
            '[[lean_lib]]\nname = "Char2Theta"\n')
        task = {"schema": "char2theta-task/v1", "id": "fixture", "mode": "prove",
                "root_module": "Char2Theta", "source_dir": "Char2Theta", "root_file": "Char2Theta.lean",
                "targets": [{"name": "Char2Theta.target", "module": "Char2Theta.Basic"},
                            {"name": "Char2Theta.anchor", "module": "Char2Theta.Basic"}],
                "editable_proofs": [{"file": "Char2Theta/Basic.lean", "declaration": "target"}],
                "protected_files": ["lean-toolchain", "lakefile.toml", "Audit.lean",
                                    "scripts/harness.py", "harness/Inspect.lean"]}
        cls.task = cls.root / "task.json"
        cls.task.write_text(json.dumps(task))
        cls.cli("init", "--task", str(cls.task), expected=0)

    @classmethod
    def tearDownClass(cls):
        cls.temp.cleanup()

    def setUp(self):
        self.file.write_text(SOURCE)
        root_file = self.root / "Char2Theta.lean"
        root_file.unlink(missing_ok=True)
        root_file.write_text("import Char2Theta.Basic\n")
        (self.root / "Char2Theta/Extra.lean").unlink(missing_ok=True)
        (self.root / "Char2Theta/Hidden").unlink(missing_ok=True)
        (self.root / "Standalone.lean").unlink(missing_ok=True)
        shutil.rmtree(self.root / "harness/vendor", ignore_errors=True)
        shutil.copy2(PROJECT / "Audit.lean", self.root / "Audit.lean")
        shutil.copy2(PROJECT / "scripts/harness.py", self.root / "scripts/harness.py")

    @classmethod
    def cli(cls, action="check", *extra, expected=1):
        program = cls.root / "scripts/harness.py" if action == "init" else cls.state / "checker.py"
        result = subprocess.run([sys.executable, str(program), action, "--root", str(cls.root),
                                 "--state", str(cls.state), *extra], text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=120)
        if result.returncode != expected:
            raise AssertionError(f"Expected exit {expected}, got {result.returncode}\n{result.stdout}")
        return result.stdout

    def mutate(self, old, new):
        self.assertIn(old, SOURCE)
        self.file.write_text(SOURCE.replace(old, new))

    def test_positive_proof_edit(self):
        self.mutate("  trivial", "  exact True.intro")
        self.assertIn("VERIFIED", self.cli(expected=0))

    def test_added_hypothesis_rejected(self):
        self.mutate("theorem target : True", "theorem target (h : False) : True")
        self.assertIn("Frozen", self.cli("check", "--stage", "contract"))

    def test_definition_change_rejected(self):
        self.mutate("def anchor : Nat := 2", "def anchor : Nat := 3")
        self.assertIn("Frozen", self.cli("check", "--stage", "contract"))

    def test_buildable_model_disagrees_with_source_at_init(self):
        # The candidate still builds and proves its own theorem, but fails the external statement.
        self.file.write_text(SOURCE.replace("Nat := 2", "Nat := 3").replace("anchor = 2", "anchor = 3"))
        rejected = self.base / "different-model"
        output = self.cli("init", "--task", str(self.task), "--state", str(rejected))
        self.assertIn("source-semantics: exit", output)
        self.assertFalse((rejected / "baseline.json").exists())

    def test_unlisted_proof_change_rejected(self):
        self.mutate("  rfl", "  simp [anchor]")
        self.assertIn("Frozen", self.cli("check", "--stage", "contract"))

    def test_context_change_rejected(self):
        self.mutate("namespace Char2Theta", "set_option autoImplicit false\nnamespace Char2Theta")
        self.assertIn("Frozen", self.cli("check", "--stage", "contract"))

    def test_removed_import_rejected(self):
        (self.root / "Char2Theta.lean").write_text("-- removed import\n")
        self.assertIn("Unimported", self.cli("check", "--stage", "static"))

    def test_new_unimported_file_rejected(self):
        (self.root / "Char2Theta/Extra.lean").write_text("theorem extra : True := by trivial\n")
        self.assertIn("Unimported", self.cli("check", "--stage", "static"))

    def test_standalone_delivery_file_rejected(self):
        (self.root / "Standalone.lean").write_text("theorem extra : True := by trivial\n")
        self.assertIn("top-level Lean source", self.cli("check", "--stage", "static"))

    def test_removed_target_checked_after_edit(self):
        self.file.write_text(SOURCE.replace("theorem target : True := by\n  trivial\n", ""))
        self.assertIn("target missing", self.cli("check", "--stage", "environment"))

    def test_changed_elaborated_type_checked_after_edit(self):
        self.mutate("theorem target : True := by\n  trivial", "theorem target : 1 = 1 := by\n  rfl")
        self.assertIn("target type changed", self.cli("check", "--stage", "environment"))

    def test_sorry_rejected_by_real_axiom_audit(self):
        self.mutate("  trivial", "  sorry")
        self.assertIn("sorryAx", self.cli())

    def test_custom_axiom_rejected_by_original_audit(self):
        self.file.write_text(SOURCE.replace("namespace Char2Theta", "namespace Char2Theta\naxiom injected : False"))
        self.assertIn("injected", self.cli("check", "--stage", "audit"))

    def test_candidate_checker_tamper_rejected_by_snapshot(self):
        (self.root / "scripts/harness.py").write_text("print('fake pass')\n")
        self.assertIn("protected file changed", self.cli("check", "--stage", "contract"))

    def test_candidate_audit_tamper_rejected(self):
        (self.root / "Audit.lean").write_text("-- disabled\n")
        self.assertIn("protected file changed", self.cli("check", "--stage", "contract"))

    def test_symlink_contract_input_rejected(self):
        root_file = self.root / "Char2Theta.lean"
        root_file.unlink()
        root_file.symlink_to(self.file)
        self.assertIn("Symlink", self.cli("check", "--stage", "contract"))

    def test_symlink_source_directory_rejected_by_full_check(self):
        hidden = self.base / "hidden-sources"
        hidden.mkdir(exist_ok=True)
        (hidden / "Unimported.lean").write_text("theorem hidden : True := by trivial\n")
        (self.root / "Char2Theta/Hidden").symlink_to(hidden, target_is_directory=True)
        output = self.cli()
        self.assertIn("Symlink", output)
        self.assertIn("REJECTED", output)

    def test_symlink_vendor_directory_rejected_by_full_check(self):
        vendor = self.root / "harness/vendor/lean4-skills"
        vendor.mkdir(parents=True)
        hidden = self.base / "hidden-vendor"
        hidden.mkdir(exist_ok=True)
        (hidden / "injected.py").write_text("print('injected')\n")
        (vendor / "Hidden").symlink_to(hidden, target_is_directory=True)
        output = self.cli()
        self.assertIn("Symlink", output)
        self.assertIn("REJECTED", output)

    def test_helper_does_not_pollute_frozen_vendor_inventory(self):
        vendor = self.root / "harness/vendor/lean4-skills"
        shutil.copytree(PROJECT / "harness/vendor/lean4-skills", vendor)
        shutil.copy2(PROJECT / "harness/vendor/lean4-skills.lock.json", vendor.parent)
        shutil.copy2(PROJECT / "scripts/lean4-tool.sh", self.root / "scripts/lean4-tool.sh")
        task = json.loads(self.task.read_text())
        task["protected_files"].append("scripts/lean4-tool.sh")
        task_file = self.base / "vendor-task.json"
        task_file.write_text(json.dumps(task))
        state = self.base / "vendor-trusted"
        init = subprocess.run([sys.executable, str(self.root / "scripts/harness.py"), "init",
                               "--root", str(self.root), "--state", str(state),
                               "--task", str(task_file)], text=True, stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT, timeout=120)
        self.assertEqual(init.returncode, 0, init.stdout)
        before = {str(p.relative_to(vendor)) for p in vendor.rglob("*") if p.is_file()}
        env = dict(os.environ)
        env.pop("PYTHONDONTWRITEBYTECODE", None)
        helper = subprocess.run(["bash", "scripts/lean4-tool.sh", "lean4-skills-run-persist", "--help"],
                                cwd=self.root, env=env, text=True, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, timeout=30)
        self.assertEqual(helper.returncode, 0, helper.stdout)
        after = {str(p.relative_to(vendor)) for p in vendor.rglob("*") if p.is_file()}
        self.assertEqual(before, after)
        checked = subprocess.run([sys.executable, str(state / "checker.py"), "check",
                                  "--root", str(self.root), "--state", str(state),
                                  "--stage", "contract"], text=True, stdout=subprocess.PIPE,
                                 stderr=subprocess.STDOUT, timeout=60)
        self.assertEqual(checked.returncode, 0, checked.stdout)
        self.assertIn("STAGE_PASSED", checked.stdout)

    def test_cannot_overwrite_baseline(self):
        self.assertIn("already exists", self.cli("init", "--task", str(self.task)))

    def test_invalid_syntax_fails_closed(self):
        self.mutate("  trivial", "  @@@")
        self.assertIn("Cannot parse", self.cli("check", "--stage", "contract"))

    def test_timeout_records_command_and_incomplete_status(self):
        fake_bin = self.base / "slow-bin"
        fake_bin.mkdir(exist_ok=True)
        fake_lake = fake_bin / "lake"
        fake_lake.write_text("#!/bin/sh\nsleep 5\n")
        fake_lake.chmod(0o755)
        before = set((self.state / "runs").iterdir())
        env = dict(os.environ, PATH=str(fake_bin) + os.pathsep + os.environ["PATH"])
        result = subprocess.run([sys.executable, str(self.state / "checker.py"), "check",
                                 "--root", str(self.root), "--state", str(self.state),
                                 "--stage", "static", "--timeout", "1"], env=env,
                                text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=15)
        self.assertEqual(result.returncode, 2, result.stdout)
        created = set((self.state / "runs").iterdir()) - before
        self.assertEqual(len(created), 1)
        record = json.loads((created.pop() / "result.json").read_text())
        self.assertEqual(record["status"], "INCOMPLETE")
        self.assertEqual(len(record["events"]), 1)
        event = record["events"][0]
        self.assertEqual(event["command"][0], "lake")
        self.assertTrue(event["timed_out"])
        self.assertEqual(event["timeout_seconds"], 1)
        self.assertIsNotNone(event["exit_code"])


if __name__ == "__main__":
    unittest.main(verbosity=2)
