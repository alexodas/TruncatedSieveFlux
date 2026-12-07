#!/usr/bin/env python3
"""Check the registered package and consistency of the active verification paths."""
import json
import pathlib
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
