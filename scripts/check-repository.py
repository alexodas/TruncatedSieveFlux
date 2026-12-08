#!/usr/bin/env python3
"""Check the registered package and consistency of the active verification paths."""
import json
import pathlib
import re
import subprocess
import tomllib

root = pathlib.Path(__file__).resolve().parents[1]
package = "palomar/theorem-01"
registered_blobs = {
    "VarianceChallenge.lean": "38bd987b147dbf0af27ca909df9f28026e813c8c",
    "VarianceSolution.lean": "2f88edcc9fc56144074a669c625c7decfc99c69d",
    "comparator.json": "ff97563366a15c9a33d74314efc781416a733560",
    "formalization.yaml": "189653da085acf7de78e8e6b90ffd1f1271c038c",
}

def git(*args):
    return subprocess.check_output(["git", *args], cwd=root, text=True).strip()

actual = set(git("ls-files", package).splitlines())
expected = {f"{package}/{name}" for name in registered_blobs}
if actual != expected:
    raise SystemExit(f"Registered package inventory changed: {actual ^ expected}")
for name, sha in registered_blobs.items():
    path = f"{package}/{name}"
    if git("hash-object", "--no-filters", path) != sha:
        raise SystemExit(f"Registered artifact changed: {path}")
    if (root / name).exists():
        raise SystemExit(f"Obsolete root duplicate: {name}")

lake = tomllib.loads((root / "lakefile.toml").read_text())
libs = {lib["name"]: lib for lib in lake["lean_lib"]}
config = json.loads((root / package / "comparator.json").read_text())
for key in ("challenge_module", "solution_module"):
    module = config[key]
    if libs[module].get("srcDir") != package:
        raise SystemExit(f"Lake/Comparator package mismatch: {module}")
print("Registered Theorem 1 package intact; active Lake and Comparator paths agree.")

# All tracked Lean source files must be represented by the explicit
# current Lake root inventory. Extend this check when introducing submodules.
sources = set(git("ls-files", "*.lean").splitlines())
expected_sources = {
    str(pathlib.PurePosixPath(lib.get("srcDir", ".")) / (module.replace(".", "/") + ".lean"))
    for lib in libs.values() for module in lib.get("roots", [lib["name"]])
}
if sources != expected_sources:
    raise SystemExit(f"Lean source inventory mismatch: {sources ^ expected_sources}")
# The immutable Challenge has the one authorized statement placeholder.
# Conservative textual guard, including comments; not a transitive axiom audit.
challenge = f"{package}/VarianceChallenge.lean"
for name in sorted(sources - {challenge}):
    for line_no, line in enumerate((root / name).read_text(encoding="utf-8").splitlines(), 1):
        if re.search(r"\b(?:sorry|admit|axiom|sorryAx)\b", line):
            raise SystemExit(f"{name}:{line_no}: forbidden proof-source token")
print("Tracked Lean root inventory complete; no forbidden proof-source tokens.")
