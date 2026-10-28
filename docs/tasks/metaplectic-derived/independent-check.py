#!/usr/bin/env python3
"""Reproduce the independent review using fresh project build artifacts.

Usage: python3 independent-check.py --source PROJECT --trusted FROZEN_STATE
       --output NEW_EXTERNAL_DIRECTORY
The output directory must not exist. Only pinned dependency packages are reused.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, required=True)
    parser.add_argument("--trusted", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    source, trusted, output = (p.resolve() for p in
                               (args.source, args.trusted, args.output))
    if output.exists() or output.is_relative_to(source):
        parser.error("--output must be a new directory outside --source")
    output.mkdir(parents=True)
    root, state = output / "project", output / "trusted"
    shutil.copytree(source, root, ignore=shutil.ignore_patterns(
        ".git", ".lake", ".harness", "__pycache__", "*.pyc"))
    (root / ".lake").mkdir()
    packages = (source / ".lake/packages").resolve(strict=True)
    (root / ".lake/packages").symlink_to(packages, target_is_directory=True)
    assert not (root / ".lake/build").exists()
    shutil.copytree(trusted, state, ignore=shutil.ignore_patterns(
        "runs", "__pycache__", "*.pyc"))
    baseline_path = state / "baseline.json"
    original = json.loads(baseline_path.read_text())
    baseline = dict(original)
    baseline["root"] = str(root)
    baseline_path.write_text(json.dumps(baseline, ensure_ascii=False, indent=2) + "\n")
    assert {k: v for k, v in original.items() if k != "root"} == {
        k: v for k, v in baseline.items() if k != "root"}
    trusted_hashes = {}
    for name in ("checker.py", "Inspect.lean", "Audit.lean"):
        assert (state / name).read_bytes() == (trusted / name).read_bytes()
        trusted_hashes[name] = sha(state / name)
        assert trusted_hashes[name] == baseline["trusted_files"][name]
    metadata = {
        "source": str(source), "original_trusted_state": str(trusted),
        "project": str(root), "copied_state": str(state),
        "reused_dependency_packages": str(packages),
        "copied_project_build": False,
        "baseline_changed_fields": ["root"],
        "trusted_sha256": trusted_hashes,
        "source_sha256": {p: sha(source / p) for p in [
            "Char2Theta/Section1/DyadicWeil.lean", "README.md",
            "docs/tasks/metaplectic-derived/PLAN.md",
            "harness/tasks/metaplectic-derived.json", "harness/tasks.json",
            "lean-toolchain", "lakefile.toml", "lake-manifest.json", "docs/Char2Theta.pdf"]},
        "events": [],
    }

    def run(name: str, command: list[str]) -> int:
        with (output / f"{name}.log").open("w") as log:
            proc = subprocess.run(command, cwd=root, stdout=log,
                                  stderr=subprocess.STDOUT, timeout=1800)
        metadata["events"].append({"stage": name, "command": command,
                                    "exit_code": proc.returncode})
        (output / "independent-result.json").write_text(
            json.dumps(metadata, ensure_ascii=False, indent=2) + "\n")
        print(f"{name}: exit {proc.returncode}", flush=True)
        return proc.returncode

    # The frozen inspector imports project modules while checking contracts.
    # Bootstrap from source before invoking the complete unmodified checker.
    if run("bootstrap-build", ["lake", "build"]):
        return 1
    if run("full-check", [sys.executable, str(state / "checker.py"), "check",
                          "--root", str(root), "--state", str(state), "--timeout", "600"]):
        return 1
    if run("semantic-check", ["lake", "env", "lean",
                              "docs/tasks/metaplectic-derived/IndependentChecks.lean"]):
        return 1
    for path, digest in metadata["source_sha256"].items():
        assert sha(source / path) == digest
        assert sha(root / path) == digest
    metadata["status"] = "VERIFIED"
    (output / "independent-result.json").write_text(
        json.dumps(metadata, ensure_ascii=False, indent=2) + "\n")
    print(f"Independent review checks VERIFIED: {output}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
