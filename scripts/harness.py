#!/usr/bin/env python3
"""Snapshot-based proof contract, build coverage and final verification (Python 3.12)."""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import signal
import subprocess
import sys
import time
import uuid


SOURCE_CONTRACTS = "harness/SourceContracts.lean"


class Rejected(Exception):
    pass


class Incomplete(Exception):
    pass


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def load(path: Path) -> dict:
    value = json.loads(path.read_text())
    if not isinstance(value, dict):
        raise Rejected(f"Expected JSON object: {path}")
    return value


def write(path: Path, value: dict) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, ensure_ascii=False, indent=2) + "\n")


def project_path(root: Path, value: str) -> Path:
    if not isinstance(value, str) or not value or Path(value).is_absolute():
        raise Rejected(f"Expected project-relative path: {value!r}")
    path = root / value
    if ".." in Path(value).parts or not path.resolve().is_relative_to(root):
        raise Rejected(f"Path escapes project: {value}")
    for part in [path, *path.parents]:
        if part == root:
            break
        if part.is_symlink():
            raise Rejected(f"Symlink is not accepted in contract inputs: {value}")
    return path


def task_config(path: Path, root: Path) -> dict:
    task = load(path)
    expected = {"schema", "id", "mode", "root_module", "source_dir", "root_file",
                "targets", "editable_proofs", "protected_files", "description"}
    if set(task) - expected or task.get("schema") != "char2theta-task/v1":
        raise Rejected("Unsupported task schema or unknown fields")
    if task.get("mode") not in ("integrity", "prove"):
        raise Rejected("Freeze formalization first; task mode must be integrity or prove")
    for field in ("id", "root_module", "source_dir", "root_file"):
        if not isinstance(task.get(field), str) or not task[field]:
            raise Rejected(f"Missing task field: {field}")
    if task["root_module"] != "Char2Theta" or task["source_dir"] != "Char2Theta" or task["root_file"] != "Char2Theta.lean":
        raise Rejected("This checker supports the Char2Theta module layout only")
    for field in ("targets", "editable_proofs", "protected_files"):
        if not isinstance(task.get(field), list):
            raise Rejected(f"Expected task array: {field}")
    if not task["targets"]:
        raise Rejected("At least one explicit delivery target is required")
    names = []
    for target in task["targets"]:
        if not isinstance(target, dict) or set(target) != {"name", "module"}:
            raise Rejected("Targets need exact name and module fields")
        if not all(isinstance(v, str) and v for v in target.values()):
            raise Rejected("Target names/modules must be nonempty strings")
        names.append(target["name"])
    if len(set(names)) != len(names):
        raise Rejected("Duplicate delivery targets")
    proofs = []
    for item in task["editable_proofs"]:
        if not isinstance(item, dict) or set(item) != {"file", "declaration"}:
            raise Rejected("Editable proofs need file and source declaration name")
        project_path(root, item["file"])
        if not isinstance(item["declaration"], str) or not item["declaration"]:
            raise Rejected("Empty source declaration name")
        proofs.append((item["file"], item["declaration"]))
    if len(set(proofs)) != len(proofs) or (task["mode"] == "integrity" and proofs):
        raise Rejected("Duplicate proofs or mutable proofs in an integrity task")
    if task["mode"] == "prove" and not proofs:
        raise Rejected("A prove task needs at least one editable proof")
    for rel in task["protected_files"]:
        if not project_path(root, rel).is_file():
            raise Rejected(f"Protected file missing: {rel}")
    return task


class Runner:
    def __init__(self, root: Path, state: Path, timeout: int):
        self.root, self.state, self.timeout = root, state, timeout
        self.log = state / "runs" / (time.strftime("%Y%m%d-%H%M%S") + "-" + uuid.uuid4().hex[:8])
        self.log.mkdir(parents=True)
        self.events: list[dict] = []
        self.headers_first = False
        self.command_trees = {}

    def run(self, stage: str, command: list[str]) -> str:
        process = subprocess.Popen(command, cwd=self.root, stdout=subprocess.PIPE,
                                   stderr=subprocess.STDOUT, start_new_session=True)
        try:
            raw = process.communicate(timeout=self.timeout)[0]
        except subprocess.TimeoutExpired:
            try:
                os.killpg(process.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            raw = process.communicate()[0]
            (self.log / f"{len(self.events):02d}-{stage}.log").write_bytes(raw)
            self.events.append({"stage": stage, "command": command,
                                "exit_code": process.returncode, "timed_out": True,
                                "timeout_seconds": self.timeout})
            raise Incomplete(f"{stage}: timed out; verification is incomplete")
        output = raw.decode("utf-8", errors="replace")
        (self.log / f"{len(self.events):02d}-{stage}.log").write_text(output)
        self.events.append({"stage": stage, "command": command, "exit_code": process.returncode,
                            "timed_out": False})
        if process.returncode:
            raise Rejected(f"{stage}: exit {process.returncode}\n{output[-4000:]}")
        return output

    def inspect(self, mode: str, *args: str) -> dict | list:
        output = self.run("inspect-" + mode, ["lake", "env", "lean", "--run",
                          str(self.state / "Inspect.lean"), mode, *args])
        records = [line.removeprefix("HARNESS_JSON:") for line in output.splitlines()
                   if line.startswith("HARNESS_JSON:")]
        if len(records) != 1:
            raise Rejected("Inspector did not return exactly one result")
        return json.loads(records[0])

    def finish(self, status: str, error: str | None = None) -> None:
        write(self.log / "result.json", {"schema": "char2theta-run/v1", "status": status,
              "root": str(self.root), "state": str(self.state), "events": self.events,
              "error": error})
        print(f"{status}: {self.log}", flush=True)


def inventory_files(root: Path, relative: str) -> list[Path]:
    directory = project_path(root, relative)
    if not directory.is_dir():
        raise Rejected(f"Inventory directory missing: {relative}")
    entries = sorted(directory.rglob("*"))
    for path in entries:
        if path.is_symlink():
            raise Rejected(f"Symlink is not accepted in inventory: {path.relative_to(root)}")
    return [path for path in entries if path.is_file()]


def source_files(root: Path, task: dict) -> list[str]:
    sources = inventory_files(root, task["source_dir"])
    unexpected = {p.name for p in root.glob("*.lean")} - {task["root_file"], "Audit.lean"}
    if unexpected:
        raise Rejected("Unexpected top-level Lean source; delivery modules belong under Char2Theta/: "
                       + ", ".join(sorted(unexpected)))
    paths = [task["root_file"], *[str(p.relative_to(root)) for p in sources if p.suffix == ".lean"]]
    for rel in paths:
        if not project_path(root, rel).is_file():
            raise Rejected(f"Source missing: {rel}")
    return sorted(paths)


def module_for(rel: str) -> str:
    return rel[:-5].replace("/", ".")


def static_coverage(runner: Runner, task: dict) -> list[str]:
    files = source_files(runner.root, task)
    headers = runner.inspect("imports", *files)
    imports = {module_for(item["file"]): item["imports"] for item in headers}
    seen = set()

    def visit(module: str) -> None:
        if module in seen:
            return
        if module not in imports:
            raise Rejected(f"Project import has no source: {module}")
        seen.add(module)
        for name in imports[module]:
            if name == task["root_module"] or name.startswith(task["root_module"] + "."):
                visit(name)

    visit(task["root_module"])
    missing = set(imports) - seen
    if missing:
        raise Rejected("Unimported delivery modules: " + ", ".join(sorted(missing)))
    print(f"PASS static-coverage ({len(files)} modules)", flush=True)
    return files


def walk(node: dict):
    yield node
    for child in node["args"]:
        yield from walk(child)


def command_tree(runner: Runner, rel: str) -> dict:
    if rel not in runner.command_trees:
        mode = "header-commands" if runner.headers_first else "commands"
        runner.command_trees[rel] = runner.inspect(mode, rel)
    return runner.command_trees[rel]


def proof_ranges(runner: Runner, rel: str, names: list[str], targets: set[str]) -> list[tuple[int, int, str, str]]:
    tree = command_tree(runner, rel)
    found: dict[str, list[tuple[int, int, str, str]]] = {name: [] for name in names}
    for command in tree["commands"]:
        for node in walk(command):
            if node["kind"] != "Lean.Parser.Command.theorem":
                continue
            identifiers = [n for n in walk(node["args"][1]) if n["kind"] == "ident"]
            if not identifiers:
                continue
            name = identifiers[0]["text"]
            if name not in found:
                continue
            namespace = command["namespace"]
            qualified = name.removeprefix("_root_.") if name.startswith("_root_.") else (
                namespace + "." + name if namespace else name)
            if qualified not in targets:
                raise Rejected(f"Frozen task has no target for editable declaration: {qualified}")
            values = [a for a in node["args"] if a["kind"] == "Lean.Parser.Command.declValSimple"]
            if len(values) != 1 or len(values[0]["args"]) < 2:
                raise Rejected(f"Unsupported proof value: {rel}:{name}")
            term = values[0]["args"][1]
            start, end = term["start"], term["end"]
            if not isinstance(start, int) or not isinstance(end, int) or start >= end:
                raise Rejected(f"Missing Lean source range: {rel}:{name}")
            found[name].append((start, end, name, qualified))
    for name, ranges in found.items():
        if len(ranges) != 1:
            raise Rejected(f"Expected one unambiguous theorem named {name!r} in {rel}; got {len(ranges)}")
    result = sorted([items[0] for items in found.values()])
    if any(a[1] > b[0] for a, b in zip(result, result[1:])):
        raise Rejected("Overlapping proof ranges")
    return result


def skeleton(runner: Runner, rel: str, names: list[str], targets: set[str]) -> tuple[str, dict]:
    raw = project_path(runner.root, rel).read_bytes()
    parts, last, resolved = [], 0, {}
    for start, end, name, qualified in proof_ranges(runner, rel, names, targets):
        resolved[name] = qualified
        if end > len(raw):
            raise Rejected("Proof range exceeds UTF-8 file size")
        parts.extend([raw[last:start], b"\x00PROOF:" + name.encode() + b"\x00"])
        last = end
    parts.append(raw[last:])
    return digest(b"".join(parts)), resolved


def contracts(runner: Runner, task: dict, files: list[str]) -> dict:
    editable: dict[str, list[str]] = {}
    for item in task["editable_proofs"]:
        if item["file"] not in files:
            raise Rejected("Editable proof file is not a delivery source")
        editable.setdefault(item["file"], []).append(item["declaration"])
    protected = set(task["protected_files"]) | {
        "lean-toolchain", "lakefile.toml", "lake-manifest.json", "Audit.lean",
        "scripts/harness.py", "harness/Inspect.lean", SOURCE_CONTRACTS, "docs/Char2Theta.pdf"}
    vendor_lock = "harness/vendor/lean4-skills.lock.json"
    if (runner.root / vendor_lock).is_file():
        protected.add(vendor_lock)
        lock = load(project_path(runner.root, vendor_lock))
        vendor_root = "harness/vendor/lean4-skills/"
        actual_files = {str(p.relative_to(runner.root)).removeprefix(vendor_root)
                        for p in inventory_files(runner.root, vendor_root)}
        if actual_files != set(lock["files"]):
            raise Rejected("Vendored workflow inventory differs from its pinned lock")
        for path, sha in lock["files"].items():
            rel = vendor_root + path
            if digest(project_path(runner.root, rel).read_bytes()) != sha:
                raise Rejected(f"Vendored workflow differs from its pin: {path}")
            protected.add(rel)
    result = {}
    for rel in sorted(set(files) | protected):
        data = project_path(runner.root, rel).read_bytes()
        names = editable.get(rel, [])
        if rel in protected and names:
            raise Rejected("Protected files cannot have editable proof bodies")
        targets = {t["name"] for t in task["targets"] if t["module"] == module_for(rel)} if names else set()
        key, resolved = skeleton(runner, rel, names, targets) if names else (None, {})
        result[rel] = {"sha256": digest(data), "proofs": names, "skeleton_sha256": key}
        if names:
            result[rel]["proof_targets"] = resolved
    return result


def contract_check(runner: Runner, baseline: dict) -> None:
    task = baseline["task"]
    if source_files(runner.root, task) != baseline["source_files"]:
        raise Rejected("Delivery source inventory changed; return to formalization before freezing a new task")
    for rel, expected in baseline["contracts"].items():
        file = project_path(runner.root, rel)
        if not file.is_file():
            raise Rejected(f"Contract file removed: {rel}")
        if digest(file.read_bytes()) == expected["sha256"]:
            continue
        targets = {t["name"] for t in task["targets"] if t["module"] == module_for(rel)}
        if not expected["proofs"] or skeleton(runner, rel, expected["proofs"], targets)[0] != expected["skeleton_sha256"]:
            raise Rejected(f"Frozen declaration/definition/context or protected file changed: {rel}")
    vendor_dir = runner.root / "harness/vendor/lean4-skills"
    if vendor_dir.exists() or vendor_dir.is_symlink():
        expected_vendor = {p for p in baseline["contracts"] if p.startswith("harness/vendor/lean4-skills/")}
        actual_vendor = {str(p.relative_to(runner.root))
                         for p in inventory_files(runner.root, "harness/vendor/lean4-skills")}
        if expected_vendor != actual_vendor:
            raise Rejected("Vendored workflow inventory changed")
    print("PASS contract", flush=True)


def environment_check(runner: Runner, task: dict, files: list[str], targets: list[dict] | None) -> list[dict]:
    env = runner.inspect("environment", task["root_module"], task["root_module"],
                         *[t["name"] for t in task["targets"]])
    missing = {module_for(p) for p in files} - set(env["modules"])
    if missing:
        raise Rejected("Final environment misses modules: " + ", ".join(sorted(missing)))
    declarations = {d["name"]: d for d in env["declarations"]}
    result = []
    for target in (targets if targets is not None else task["targets"]):
        actual = declarations.get(target["name"])
        if actual is None or actual["module"] != target["module"]:
            raise Rejected(f"Final target missing or in wrong module: {target['name']}")
        if "type" in target and actual["type"] != target["type"]:
            raise Rejected(f"Elaborated target type changed: {target['name']}")
        result.append(actual)
    print(f"PASS final-environment ({len(result)} targets)", flush=True)
    return result


def source_semantics(runner: Runner) -> None:
    runner.run("source-semantics", ["lake", "env", "lean", "-DwarningAsError=true",
               str(runner.state / "source" / SOURCE_CONTRACTS)])
    print("PASS source-semantics", flush=True)


def proof_progress(runner: Runner, task: dict, frozen: dict) -> dict:
    goals = [{"name": frozen[p["file"]]["proof_targets"][p["declaration"]],
              "module": module_for(p["file"])} for p in task["editable_proofs"]]
    rows = runner.inspect("progress", task["root_module"], *[t["name"] for t in goals])
    if [(r["name"], r["module"]) for r in rows] != [(t["name"], t["module"]) for t in goals]:
        raise Rejected("Checkpoint targets differ from the frozen task")
    return progress_record(runner, task, rows)


def progress_record(runner: Runner, task: dict, rows: list[dict]) -> dict:
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    for row in rows:
        unexpected = set(row["axioms"]) - allowed
        row["status"] = ("pending" if row.get("pending") and not unexpected else
                         "checked" if not unexpected else
                         "pending" if unexpected == {"sorryAx"} else "blocked")
    pending = [row for row in rows if row["status"] != "checked"]
    return {"task": task["id"], "run": runner.log.name, "source": task.get("description"),
            "selection": "first non-checked proof in frozen editable_proofs order",
            "status": "IN_PROGRESS" if pending else "PROOFS_CHECKED", "goals": rows,
            "completed": [row["name"] for row in rows if row["status"] == "checked"],
            "next": pending[0]["name"] if pending else None}


def publish_progress(runner: Runner, record: dict) -> None:
    write(runner.log / "progress.json", record)
    temporary = runner.state / (runner.log.name + ".tmp")
    write(temporary, record)
    temporary.replace(runner.state / "progress.json")
    print(f"CHECKPOINT {record['status']}: {runner.log / 'progress.json'}", flush=True)
    if record.get("next"):
        print(f"NEXT {record['next']}", flush=True)


def header_dependencies(runner: Runner, task: dict) -> str:
    paths = {item["file"] for item in task["editable_proofs"]}
    if task["mode"] != "prove" or len(paths) != 1:
        raise Rejected("Header freezing requires one editable proof module")
    rel = paths.pop()
    imports = runner.inspect("imports", rel)[0]["imports"]
    imports = [m for m in imports if m.split(".")[0] not in {"Init", "Lean", "Std", "Lake"}]
    if imports:
        runner.run("build-imports", ["lake", "build", *imports])
    return rel


def header_checkpoint(runner: Runner, task: dict, frozen: dict, rel: str,
                      initial: bool = False, final: bool = False) -> tuple[list[dict], dict]:
    """Check original headers by kernel conversion, including proof irrelevance for instances."""
    raw = project_path(runner.root, rel).read_bytes()
    targets = frozen[rel]["proof_targets"]
    order = [targets[p["declaration"]] for p in task["editable_proofs"]]
    if set(order) != {t["name"] for t in task["targets"]}:
        raise Rejected("A header-first task lists precisely its editable theorems")
    pending, omitted, reference = set(), [], []
    scopes = {"namespace", "section", "end", "open", "variable", "set_option",
              "noncomputableSection", "notation", "mixfix"}
    for command in command_tree(runner, rel)["commands"]:
        for node in walk(command):
            if node["kind"] != "Lean.Parser.Command.theorem":
                continue
            keyword, ident, sig, value = node["args"]
            name = ident["args"][0]["text"]
            if name not in targets:
                continue
            start, end = command["start"], command["end"]
            proof = value["args"][1]
            if raw[proof["start"]:proof["end"]].split() == [b"by", b"done"]:
                pending.add(targets[name])
                omitted.append((start, end))
            if initial:
                ty = sig["args"][-1]
                if ty["kind"] != "Lean.Parser.Term.typeSpec":
                    raise Rejected(f"An explicit conclusion is required: {name}")
                i, colon = ident["args"][0]["end"], ty["args"][0]["end"]
                reference.append(b"set_option linter.unusedVariables false in\n" +
                    raw[start:keyword["start"]] + b"def" + raw[keyword["end"]:i] +
                    b".harnessStatement" + raw[i:colon] + b" Prop :=" + raw[colon:value["start"]])
            break
        else:
            if initial and command["kind"].removeprefix("Lean.Parser.Command.") in scopes:
                reference.append(raw[command["start"]:command["end"]])
    checked = [n for n in order if n not in pending]
    if checked != order[:len(checked)] or (initial and checked) or (final and pending):
        raise Rejected("Expected the frozen theorem order and the required number of completed proofs")
    headers = runner.state / "headers.lean.inc"
    if initial:
        headers.write_bytes(b"\n".join(reference) + b"\n")
    saved = runner.log / "source" / rel
    saved.parent.mkdir(parents=True)
    saved.write_bytes(raw)
    for start, end in reversed(omitted):
        raw = raw[:start] + raw[end:]
    overlay = runner.log / "elaboration"
    source = overlay / "HeaderCheckpoint.lean"
    overlay.mkdir()
    source.write_bytes((b"import Char2Theta\n" if final else raw) + b"\n" + headers.read_bytes())
    runner.run("elaborate-headers", ["lake", "env", "lean", "-DwarningAsError=true",
               "--root=" + str(overlay), "-o", str(source.with_suffix(".olean")), str(source)])
    owner = module_for(rel) if final else "HeaderCheckpoint"
    rows = runner.inspect("header-progress", str(overlay), module_for(rel), owner, *order)
    if [r["name"] for r in rows] != order or {r["name"] for r in rows if r["pending"]} != pending:
        raise Rejected("Checked declarations did not match the frozen targets")
    actual = [{k: row[k] for k in ("name", "module", "kind", "type")} for row in rows]
    for row in rows:
        del row["type"]
        del row["kind"]
        if set(row["axioms"]) - {"propext", "Classical.choice", "Quot.sound"}:
            raise Rejected(f"Unexpected axiom dependency for {row['name']}")
    return actual, progress_record(runner, task, rows)


def init(args, root: Path, state: Path) -> None:
    if state.exists():
        raise Rejected("State directory already exists; never overwrite or silently advance a baseline")
    task = task_config(Path(args.task).resolve(), root)
    state.mkdir(parents=True)
    shutil.copy2(Path(__file__), state / "checker.py")
    shutil.copy2(root / "harness/Inspect.lean", state / "Inspect.lean")
    shutil.copy2(root / "Audit.lean", state / "Audit.lean")
    runner = Runner(root, state, args.timeout)
    try:
        files = static_coverage(runner, task)
        runner.headers_first = args.freeze_headers
        if runner.headers_first:
            rel = header_dependencies(runner, task)
        else:
            runner.run("build", ["lake", "build"])
        frozen = contracts(runner, task, files)
        if runner.headers_first:
            targets, progress = header_checkpoint(runner, task, frozen, rel, initial=True)
        else:
            targets = environment_check(runner, task, files, None)
        for rel, contract in frozen.items():
            original = project_path(root, rel)
            saved = state / "source" / rel
            saved.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(original, saved)
            if digest(saved.read_bytes()) != contract["sha256"]:
                raise Rejected(f"Source drift during baseline creation: {rel}")
        for copy, rel in (("checker.py", "scripts/harness.py"), ("Inspect.lean", "harness/Inspect.lean"),
                          ("Audit.lean", "Audit.lean")):
            if digest((state / copy).read_bytes()) != frozen[rel]["sha256"]:
                raise Incomplete(f"Runner changed during baseline creation: {rel}")
        if not runner.headers_first:
            source_semantics(runner)
        baseline = {"schema": "char2theta-baseline/v1", "task": task, "root": str(root),
                    "source_files": files, "contracts": frozen, "targets": targets,
                    "trusted_files": {name: digest((state / name).read_bytes()) for name in
                                      ("checker.py", "Inspect.lean", "Audit.lean", "source/" + SOURCE_CONTRACTS)}}
        if runner.headers_first:
            baseline["freeze_headers"] = True
            baseline["trusted_files"]["headers.lean.inc"] = digest((state / "headers.lean.inc").read_bytes())
            publish_progress(runner, progress)
        elif task["mode"] == "prove":
            publish_progress(runner, proof_progress(runner, task, frozen))
        write(state / "baseline.json", baseline)
        if args.activate:
            write(root / ".harness/active.json", {"state": str(state)})
        runner.finish("BASELINE_CREATED")
    except (Rejected, Incomplete) as exc:
        runner.finish("BASELINE_INCOMPLETE", str(exc))
        raise


def check(args, root: Path, state: Path) -> None:
    baseline = load(state / "baseline.json")
    if baseline.get("schema") != "char2theta-baseline/v1" or baseline.get("root") != str(root):
        raise Rejected("Unsupported baseline or different project path")
    for name, sha in baseline["trusted_files"].items():
        if digest((state / name).read_bytes()) != sha:
            raise Rejected(f"Trusted runner snapshot changed: {name}")
    if Path(__file__).resolve() != state / "checker.py":
        os.execv(sys.executable, [sys.executable, str(state / "checker.py"), *sys.argv[1:]])
    runner = Runner(root, state, args.timeout)
    runner.headers_first = baseline.get("freeze_headers", False)
    track = args.stage in ("all", "progress") and baseline["task"]["mode"] == "prove"
    try:
        if args.stage == "progress" and not track:
            raise Rejected("Proof progress requires an active prove task")
        candidate_hashes = {rel: digest(project_path(root, rel).read_bytes())
                            for rel in baseline["contracts"]}
        if args.stage in ("all", "contract", "progress"):
            contract_check(runner, baseline)
        if args.stage in ("all", "static"):
            static_coverage(runner, baseline["task"])
        partial = runner.headers_first and args.stage == "progress"
        if partial:
            rel = header_dependencies(runner, baseline["task"])
            _, progress = header_checkpoint(runner, baseline["task"], baseline["contracts"], rel)
        elif args.stage in ("all", "environment", "semantics", "audit", "progress"):
            runner.run("build", ["lake", "build"])
            print("PASS build", flush=True)
        if args.stage in ("all", "environment"):
            expected = baseline["targets"]
            if runner.headers_first:
                # The frozen source predicate is compared to the real project theorem by the kernel.
                # Generated instance-proof names in serialized expressions can differ across builds.
                expected = baseline["task"]["targets"]
                rel = baseline["task"]["editable_proofs"][0]["file"]
                header_checkpoint(runner, baseline["task"], baseline["contracts"], rel, final=True)
            environment_check(runner, baseline["task"], baseline["source_files"], expected)
        if not partial:
            progress = proof_progress(runner, baseline["task"], baseline["contracts"]) if track else None
        if args.stage in ("all", "semantics"):
            source_semantics(runner)
        if args.stage in ("all", "audit"):
            output = runner.run("audit", ["lake", "env", "lean", str(state / "Audit.lean")])
            print(output.strip(), flush=True)
        for rel, expected in candidate_hashes.items():
            if digest(project_path(root, rel).read_bytes()) != expected:
                raise Incomplete(f"Candidate changed during verification: {rel}")
        if source_files(root, baseline["task"]) != baseline["source_files"]:
            raise Rejected("Delivery inventory changed during verification")
        if progress is not None:
            publish_progress(runner, progress)
        runner.finish("VERIFIED" if args.stage == "all" else "STAGE_PASSED")
    except (Rejected, Incomplete, OSError) as exc:
        if track:
            publish_progress(runner, {"status": "UNAVAILABLE", "task": baseline["task"]["id"],
                                      "run": runner.log.name, "error": str(exc)})
        runner.finish("INCOMPLETE" if isinstance(exc, Incomplete) else "REJECTED", str(exc))
        raise


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("init", "check"))
    parser.add_argument("--root", type=Path, default=Path.cwd())
    parser.add_argument("--state", type=Path)
    parser.add_argument("--task")
    parser.add_argument("--freeze-headers", action="store_true",
                        help="initialize a prove baseline before any proof, using 'by done' for open goals")
    parser.add_argument("--activate", action="store_true")
    parser.add_argument("--stage", choices=("all", "contract", "static", "environment", "semantics", "audit", "progress"), default="all")
    parser.add_argument("--timeout", type=int, default=600)
    args = parser.parse_args()
    root = args.root.resolve()
    try:
        if args.freeze_headers and args.action != "init":
            raise Rejected("--freeze-headers is an initialization option")
        if args.timeout < 1:
            raise Rejected("Timeout must be positive")
        state_arg = args.state
        if state_arg is None and args.action == "check":
            pointer = root / ".harness/active.json"
            if not pointer.is_file():
                raise Rejected("No active task. Run init with --task TASK --state OUTSIDE_PROJECT --activate")
            state_arg = Path(load(pointer)["state"])
        if state_arg is None or (args.action == "init" and args.task is None):
            raise Rejected("init requires --task and --state; check requires a state or active task")
        state = state_arg.resolve()
        if state.is_relative_to(root):
            raise Rejected("Trusted state must be outside the candidate project")
        (init if args.action == "init" else check)(args, root, state)
        return 0
    except Incomplete as exc:
        print(f"INCOMPLETE: {exc}", file=sys.stderr)
        return 2
    except (Rejected, OSError, ValueError, KeyError, TypeError) as exc:
        print(f"REJECTED: {exc}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
