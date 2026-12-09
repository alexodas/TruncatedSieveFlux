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
active_package = "palomar/theorem-02"
candidate_files = {"OscillationChallenge.lean", "OscillationSolution.lean",
                   "comparator.json", "formalization.yaml"}
candidate_actual = set(git("ls-files", active_package).splitlines())
if candidate_actual != {f"{active_package}/{name}" for name in candidate_files}:
    raise SystemExit("Active candidate inventory mismatch")
for name in candidate_files:
    if (root / name).exists():
        raise SystemExit(f"Obsolete root duplicate: {name}")

for package_path in (package, active_package):
    config = json.loads((root / package_path / "comparator.json").read_text())
    for key in ("challenge_module", "solution_module"):
        module = config[key]
        if libs[module].get("srcDir") != package_path:
            raise SystemExit(f"Lake/Comparator package mismatch: {module}")
    if set(config["permitted_axioms"]) != {"propext", "Classical.choice", "Quot.sound"}:
        raise SystemExit(f"Unexpected foundational allowlist: {package_path}")
active_config = json.loads((root / active_package / "comparator.json").read_text())
if active_config["theorem_names"] != [
        "TruncatedSieveFluxOscillationComparator.variance_quarterPower_oscillation"]:
    raise SystemExit("Unexpected active Comparator theorem")
if active_config.get("definition_names") != []:
    raise SystemExit("M006 has fixed definitions, not definition holes")
active_challenge = f"{active_package}/OscillationChallenge.lean"
challenge_text = (root / active_challenge).read_text()
if not challenge_text.startswith("module\n\npublic import Mathlib\n"):
    raise SystemExit("The M006 Challenge must be a Mathlib-only module")
imports = re.findall(r"^\s*(?:(?:public|private|meta)\s+)*import\b[^\n]*",
                     challenge_text, flags=re.MULTILINE)
if [line.strip() for line in imports] != ["public import Mathlib"]:
    raise SystemExit("Unexpected M006 Challenge import")
if re.findall(r"\b(?:sorry|admit|axiom|sorryAx)\b", challenge_text) != ["sorry"]:
    raise SystemExit("The M006 Challenge must contain exactly one statement placeholder")
print("Registered Theorem 1 package intact; active M006 Lake and Comparator paths agree.")

# All tracked Lean source files must be represented by the explicit
# current Lake root inventory. Extend this check when introducing submodules.
sources = set(git("ls-files", "*.lean").splitlines())
expected_sources = {
    str(pathlib.PurePosixPath(lib.get("srcDir", ".")) / (module.replace(".", "/") + ".lean"))
    for lib in libs.values() for module in lib.get("roots", [lib["name"]])
}
if sources != expected_sources:
    raise SystemExit(f"Lean source inventory mismatch: {sources ^ expected_sources}")
# Check current intake source requirements without altering archived files.
# Skip comments, including nested block comments, to find the first token.
def first_token(text):
    i = 0
    while i < len(text):
        if text[i].isspace():
            i += 1
        elif text.startswith("--", i):
            j = text.find("\n", i)
            i = len(text) if j < 0 else j + 1
        elif text.startswith("/-", i):
            depth = 1
            i += 2
            while i < len(text) and depth:
                if text.startswith("/-", i):
                    depth += 1
                    i += 2
                elif text.startswith("-/", i):
                    depth -= 1
                    i += 2
                else:
                    i += 1
            if depth:
                raise SystemExit("Unterminated header comment")
        else:
            return re.match(r"[A-Za-z_][A-Za-z_0-9]*", text[i:]).group(0) if re.match(r"[A-Za-z_][A-Za-z_0-9]*", text[i:]) else text[i]
    return ""

for name in sorted(sources):
    source = root / name
    if source.is_symlink():
        raise SystemExit(f"Lean source symlink: {name}")
    content = source.read_text(encoding="utf-8")
    if len(content.splitlines()) > 10000:
        raise SystemExit(f"Lean source exceeds 10000 lines: {name}")
    if first_token(content) != "module":
        raise SystemExit(f"Missing module header: {name}")
    if name.endswith("Challenge.lean") and (
            len(content.splitlines()) > 1000 or len(content.encode("utf-8")) > 100 * 1024):
        raise SystemExit(f"Challenge exceeds source limits: {name}")
print("All tracked Lean sources have module headers and meet source size limits.")

# Each explicitly selected or archived Challenge has one authorized
# statement placeholder. All other tracked Lean files remain guarded.
# Conservative textual guard, including comments; not a transitive axiom audit.
challenges = {f"{package}/VarianceChallenge.lean", active_challenge}
for name in sorted(sources - challenges):
    for line_no, line in enumerate((root / name).read_text(encoding="utf-8").splitlines(), 1):
        if re.search(r"\b(?:sorry|admit|axiom|sorryAx)\b", line):
            raise SystemExit(f"{name}:{line_no}: forbidden proof-source token")
print("Tracked Lean root inventory complete; no forbidden proof-source tokens.")
