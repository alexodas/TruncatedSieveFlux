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

# Preserve the exact retained earlier candidate artifacts.
archived_blobs = {
    "palomar/theorem-07/GeometryChallenge.lean": "00e0f1064c59a00a5322067fbc331ca54f8351ec",
    "palomar/theorem-07/GeometrySolution.lean": "24d7a4aeb1780d1f9d0a9a4cbcae7a98d7d08459",
    "palomar/theorem-07/comparator.json": "e45448b9903d58aac3781b693eb9e9a1925afd05",
    "palomar/theorem-07/formalization.yaml": "1b53996890747b539d31da22be13fcdc440be446",
    "palomar/theorem-06/MarginalChallenge.lean": "48a465702e515ea671b03c205fe6934b124e18f9",
    "palomar/theorem-06/MarginalSolution.lean": "d05e311064e05e3ac39480e5cae7bd17d6260ba3",
    "palomar/theorem-06/comparator.json": "ac8c277ad142fa73297671af7003f33fea82c7fc",
    "palomar/theorem-06/formalization.yaml": "8983956258a02872a104ff62842cc1bb2f39cdd9",
    "palomar/theorem-02/OscillationChallenge.lean": "3e191fa7a3a9e82155bd9398a339083de825f6d4",
    "palomar/theorem-02/OscillationSolution.lean": "bfdc04934b4bdbd21f4d1927be194f33c295297b",
    "palomar/theorem-02/comparator.json": "c16ec0ff83d5ae840e7b23cc78aab76318d88b72",
    "palomar/theorem-02/formalization.yaml": "e33a57ae474484c9da9a7c9f0c09f0d71989ec5e",
    "palomar/theorem-03/SpectrographChallenge.lean": "3c3d1ca03702f0ad69f3293d3415e6e244505e67",
    "palomar/theorem-03/SpectrographSolution.lean": "10b1696120dfaded501ceeb1442373f39c487d3c",
    "palomar/theorem-03/comparator.json": "2c1dc002629851f65f41a97e530fd1dcd3a3cefe",
    "palomar/theorem-03/formalization.yaml": "f83a0bc99ea066056aa600fa952a23af1cf72f17",
    "palomar/theorem-04/GeneralSpectrographChallenge.lean": "a31b92104e7006999339a6b0f72cd2864c18e42f",
    "palomar/theorem-04/GeneralSpectrographSolution.lean": "e1c0f84c1169f0c91346b6143180983ab1fe3b6f",
    "palomar/theorem-04/comparator.json": "ef7f950fa633d874b3a2f9a884bb0e59b1424cc8",
    "palomar/theorem-04/formalization.yaml": "5fe3f7b374a465d8bf091f57a86dbb0535f3c500",
    "palomar/theorem-05/AQCChallenge.lean": "c74b4fc1e078eb10b053b3af10e937b97a88eb6f",
    "palomar/theorem-05/AQCSolution.lean": "22ff24dce6d0c0365c736a2205f376723f4fdbc8",
    "palomar/theorem-05/comparator.json": "2594af800ca4863fe778e350f014fec51d43328f",
    "palomar/theorem-05/formalization.yaml": "78f428c8100e12495ffc2e1d57c6833c58ea1daf",
}
for archived_dir in ("palomar/theorem-02", "palomar/theorem-03", "palomar/theorem-04", "palomar/theorem-05", "palomar/theorem-06", "palomar/theorem-07"):
    expected = {p for p in archived_blobs if p.startswith(archived_dir + "/")}
    if set(git("ls-files", archived_dir).splitlines()) != expected:
        raise SystemExit(f"Archived package inventory changed: {archived_dir}")
    for path in expected:
        if git("hash-object", "--no-filters", path) != archived_blobs[path]:
            raise SystemExit(f"Archived artifact changed: {path}")

lake = tomllib.loads((root / "lakefile.toml").read_text())
libs = {lib["name"]: lib for lib in lake["lean_lib"]}
def check_comparator_paths(package_path, config):
    for key in ("challenge_module", "solution_module"):
        module = config[key]
        if libs[module].get("srcDir") != package_path:
            raise SystemExit(f"Lake/Comparator package mismatch: {module}")
    if set(config["permitted_axioms"]) != {"propext", "Classical.choice", "Quot.sound"}:
        raise SystemExit(f"Unexpected foundational allowlist: {package_path}")


def check_candidate(package_path, challenge, solution, theorem):
    candidate_files = {f"{challenge}.lean", f"{solution}.lean",
                       "comparator.json", "formalization.yaml"}
    actual = set(git("ls-files", package_path).splitlines())
    if actual != {f"{package_path}/{name}" for name in candidate_files}:
        raise SystemExit(f"Candidate inventory mismatch: {package_path}")
    for name in candidate_files:
        if (root / name).exists():
            raise SystemExit(f"Obsolete root duplicate: {name}")

    config = json.loads((root / package_path / "comparator.json").read_text())
    check_comparator_paths(package_path, config)
    if (config["challenge_module"], config["solution_module"]) != (challenge, solution):
        raise SystemExit(f"Unexpected Comparator modules: {package_path}")
    theorems = [theorem] if isinstance(theorem, str) else theorem
    if config["theorem_names"] != theorems or config.get("definition_names") != []:
        raise SystemExit(f"Unexpected theorem or definition targets: {package_path}")

    challenge_path = f"{package_path}/{challenge}.lean"
    statement = (root / challenge_path).read_text()
    if not statement.startswith("module\n\npublic import Mathlib\n"):
        raise SystemExit(f"Challenge must be a Mathlib-only module: {challenge_path}")
    imports = re.findall(r"^\s*(?:(?:public|private|meta)\s+)*import\b[^\n]*",
                         statement, flags=re.MULTILINE)
    if [line.strip() for line in imports] != ["public import Mathlib"]:
        raise SystemExit(f"Unexpected Challenge import: {challenge_path}")
    if re.findall(r"\b(?:sorry|admit|axiom|sorryAx)\b", statement) != ["sorry"] * len(theorems):
        raise SystemExit(f"Challenge must contain one statement placeholder per selected theorem: {challenge_path}")
    return challenge_path


check_comparator_paths(package, json.loads((root / package / "comparator.json").read_text()))
oscillation_challenge = check_candidate(
    "palomar/theorem-02", "OscillationChallenge", "OscillationSolution",
    "TruncatedSieveFluxOscillationComparator.variance_quarterPower_oscillation",
)
spectrograph_challenge = check_candidate(
    "palomar/theorem-03", "SpectrographChallenge", "SpectrographSolution",
    "TruncatedSieveFluxSpectrographComparator.fixed_cutoff_two_spectrograph",
)
general_challenge = check_candidate(
    "palomar/theorem-04", "GeneralSpectrographChallenge", "GeneralSpectrographSolution",
    ["TruncatedSieveFluxGeneralSpectrographComparator.universal_covariance_inversion","TruncatedSieveFluxGeneralSpectrographComparator.finite_noisy_covariance_recovery","TruncatedSieveFluxGeneralSpectrographComparator.calibrated_exact_spectral_correspondence","TruncatedSieveFluxGeneralSpectrographComparator.diagonal_first_observable_cutoff","TruncatedSieveFluxGeneralSpectrographComparator.diagonal_sparse_exact_identifiability","TruncatedSieveFluxGeneralSpectrographComparator.diagonal_sparse_noisy_identifiability","TruncatedSieveFluxGeneralSpectrographComparator.rational_diagonal_decoder_correct","TruncatedSieveFluxGeneralSpectrographComparator.ideal_zeta_spectrometer"],
)
aqc_challenge = check_candidate(
    "palomar/theorem-05", "AQCChallenge", "AQCSolution",
    ["TruncatedSieveFluxAQCComparator.classicalQuantumCorrelationTheorem","TruncatedSieveFluxAQCComparator.arithmeticEntanglementTheorem","TruncatedSieveFluxAQCComparator.moebiusQuantumCoherenceTheorem"],
)
marginal_challenge = check_candidate(
    "palomar/theorem-06", "MarginalChallenge", "MarginalSolution",
    "TruncatedSieveFluxMarginalComparator.physical_prime_marginal_bound",
)
geometry_challenge = check_candidate(
    "palomar/theorem-07", "GeometryChallenge", "GeometrySolution",
    "TruncatedSieveFluxGeometryComparator.radial_geometry_separable_limit",
)
protection_challenge = check_candidate(
    "palomar/theorem-08", "ProtectionChallenge", "ProtectionSolution",
    "TruncatedSieveFluxProtectionComparator.optimal_prime_protection",
)
# The active project's description uses a literal YAML block. Check the
# serialized text without adding a YAML dependency to the Lean workflow.
readme = (root / "README.md").read_text(encoding="utf-8")
metadata = (root / "palomar/theorem-08/formalization.yaml").read_text(encoding="utf-8")
section = re.search(
    r"^#### 1\.1\.8\. ([^\n]+)\n\n(.+?)\n\n(?=^\[Complete proof and intermediate results\])",
    readme, re.MULTILINE | re.DOTALL,
)
if not section:
    raise SystemExit("Cannot locate the scientific account in README §1.1.8")
title, description = section.groups()
literal = "\n".join("    " + line if line else "" for line in description.splitlines())
expected = f'project:\n  name: {json.dumps(title, ensure_ascii=False)}\n  description: |-\n{literal}\n'
if not re.search(r"^" + re.escape(expected) + r"(?=  \w)", metadata, re.MULTILINE):
    raise SystemExit("Mismatch between README §1.1.8 and theorem-08 project name or description")
print("Quantum protection title and scientific description agree.")

print("Registered package intact; all candidate Lake and Comparator paths agree.")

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

# Each explicitly selected or archived Challenge has authorized
# statement placeholders matching its selected theorem inventory. All other tracked Lean files remain guarded.
# Conservative textual guard, including comments; not a transitive axiom audit.
challenges = {f"{package}/VarianceChallenge.lean", oscillation_challenge, spectrograph_challenge, general_challenge, aqc_challenge, marginal_challenge, geometry_challenge, protection_challenge}
for name in sorted(sources - challenges):
    for line_no, line in enumerate((root / name).read_text(encoding="utf-8").splitlines(), 1):
        if re.search(r"\b(?:sorry|admit|axiom|sorryAx)\b", line):
            raise SystemExit(f"{name}:{line_no}: forbidden proof-source token")
print("Tracked Lean root inventory complete; no forbidden proof-source tokens.")
