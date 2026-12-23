#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."

for command in python3 bwrap lake lean; do
  if ! command -v "$command" >/dev/null 2>&1; then
    echo "Required command not found: $command" >&2
    exit 1
  fi
done

config_source=${1:-palomar/theorem-08/comparator.json}

lake exe cache get

case "$config_source" in
  palomar/theorem-01/comparator.json)
    lake build VarianceChallenge VarianceSolution
    ;;
  palomar/theorem-02/comparator.json)
    lake build OscillationChallenge OscillationSolution
    ;;
  palomar/theorem-03/comparator.json)
    lake build SpectrographChallenge SpectrographSolution
    ;;
  palomar/theorem-04/comparator.json)
    lake build GeneralSpectrographChallenge GeneralSpectrographSolution
    ;;
  palomar/theorem-05/comparator.json)
    # Stop on a failed Challenge before attempting the larger Solution.
    timeout 10m lake build AQCChallenge
    timeout 10m lake build AQCSolution
    ;;
  palomar/theorem-08/comparator.json)
    lake build ProtectionChallenge ProtectionSolution
    lake env leanchecker ProtectionSolution
    ;;
  palomar/theorem-07/comparator.json)
    lake build GeometryChallenge GeometrySolution
    ;;
  palomar/theorem-06/comparator.json)
    lake build MarginalChallenge MarginalSolution
    ;;
  *)
    echo "Unsupported Comparator config: $config_source" >&2
    exit 1
    ;;
esac

prefix=$(lean --print-prefix)
for executable in leanexport leanchecker nanoda_bin con-ron; do
  if [ ! -x "$prefix/bin/$executable" ]; then
    echo "Toolchain does not provide $executable" >&2
    exit 1
  fi
done

config=$(mktemp "${TMPDIR:-/tmp}/truncated-sieve-comparator.XXXXXX")
trap 'rm -f "$config"' EXIT

python3 - "$prefix" "$config" "$config_source" <<'PY'
import json
import pathlib
import sys
prefix, destination, source = sys.argv[1:]
config = json.loads(pathlib.Path(source).read_text())
config['external_kernels'] = {
    'nanoda': [str(pathlib.Path(prefix) / 'bin' / 'nanoda_bin')],
    'con-ron': [str(pathlib.Path(prefix) / 'bin' / 'con-ron')],
}
pathlib.Path(destination).write_text(json.dumps(config, indent=2) + '\n')
PY

# A fixed definition may elaborate differently in the larger Solution
# environment. On comparison failure, retain the original failure status
# and print elaborated terms (including implicit arguments) for diagnosis.
if lake comparator --config "$config"; then
  exit 0
else
  status=$?
  if [ "$config_source" = palomar/theorem-07/comparator.json ]; then
    audit=$(mktemp ./ComparatorAuditXXXXXX.lean)
    audit_dir=$(mktemp -d)
    trap 'rm -f "$config" "$audit"; rm -rf "$audit_dir"' EXIT
    for module_name in GeometryChallenge GeometrySolution; do
      {
        printf 'module\n\nimport all %s\n\n' "$module_name"
        printf '%s\n' 'set_option pp.all true' 'set_option pp.universes true'
        printf '%s\n' '#check @TruncatedSieveFluxGeometryComparator.radial_geometry_separable_limit'
        for decl in GeometrySpec.Register.primeSector GeometrySpec.Register.cutoffState GeometrySpec.Model.marginal GeometrySpec.Model.CRT.frame GeometrySpec.Model.CRT.periodCoherence GeometrySpec.Model.CRT.embeddedMarginal GeometrySpec.Model.CRT.fullySeparableLimit; do
          printf '#print %s\n' "$decl"
        done
      } > "$audit"
      lake env lean "$audit" > "$audit_dir/$module_name.txt" 2>&1 || cat "$audit_dir/$module_name.txt" >&2
    done
    diff -u "$audit_dir/GeometryChallenge.txt" "$audit_dir/GeometrySolution.txt" || true
  elif [ "$config_source" = palomar/theorem-04/comparator.json ]; then
    audit=$(mktemp ./ComparatorAuditXXXXXX.lean)
    audit_dir=$(mktemp -d)
    trap 'rm -f "$config" "$audit"; rm -rf "$audit_dir"' EXIT
    for module_name in GeneralSpectrographChallenge GeneralSpectrographSolution; do
      {
        printf 'module\n\nimport all %s\n\n' "$module_name"
        printf '%s\n' 'set_option pp.all true' 'set_option pp.universes true'
        for definition in roundingError errorMean covariance Q W L decode coefficient P calibrated eulerFactor zeroSpectrum poleSpectrum SignModel signedSignal signedMean diagonalVariance oddResponse rationalCompletion rationalVariance rationalOddResponse nearestSign predictSign greedyStep greedySigns rationalDecode Compatible; do
          printf '#print TruncatedSieveFluxGeneralSpectrographComparator.%s\n' "$definition"
        done
      } > "$audit"
      if lake env lean "$audit" > "$audit_dir/$module_name.txt" 2>&1; then
        :
      else
        cat "$audit_dir/$module_name.txt" >&2
      fi
    done
    echo "Difference in elaborated definitions (Challenge vs Solution):"
    diff -u "$audit_dir/GeneralSpectrographChallenge.txt" "$audit_dir/GeneralSpectrographSolution.txt" || true
  elif [ "$config_source" = palomar/theorem-05/comparator.json ]; then
    audit=$(mktemp ./ComparatorAuditXXXXXX.lean)
    audit_dir=$(mktemp -d)
    trap 'rm -f "$config" "$audit"; rm -rf "$audit_dir"' EXIT
    for module_name in AQCChallenge AQCSolution; do
      {
        printf 'module\n\nimport all %s\n\n' "$module_name"
        printf '%s\n' 'set_option pp.all true' 'set_option pp.universes true' 'set_option pp.proofs true'
        for definition in moebiusReal modularFractionMean centeredModularFraction squarefreeDensityTerm squarefreeDensity RegisterMatrix cyclicTranslation congruenceProjector congruenceDifference primeSector residueIndex residueIndex_val ketPair primeKetWeight primeUnitKet modEq_finset_prod finiteCRTCoordinates finiteCRTCoordinates_apply finiteCRTCoordinates_bijective finiteCRTEquiv primeRegisterDim primeRegisterDim_eq primeRegisterDim_pos primeRegisterDim_product primeRegisterDim_pairwise primeCRTEquiv tensorMatrix SectorLabels sectorPeriod globalSector cutoffDimension cutoffDimension_pos cutoffSectorLabels cutoffTotientWeight cutoffProjector cutoffKetWeight cutoffState symmetricTranslation primeThreshold primeCorrelationOperator ketOuter primeCoherenceOperator physicalTensorOperator correlationLocalFactor globalCorrelationOperator coherenceLocalFactor globalCoherenceTransition globalCoherenceObservable registerNorm registerContraction pureBasisDephase productRegisterKet productFourierKet ComplementIndex coordinateComplement_mem coordinateSplit coordinateJoin coordinateJoin_split coordinateSplit_join coordinateBipartition PrimeComplement primeBipartitionEquiv partialTraceKetOuter cutoffPrimeReducedState primeSectorVector cutoffPrimeReducedEntry cutoffPrimeSectorVector cutoffPrimePurity localFourierRoot localFourierKet canonicalProductFourierDephase groupComplement_mem groupCoordinateSplit groupCoordinateJoin groupCoordinateJoin_split groupCoordinateSplit_join groupCoordinateEquiv GroupCoordinates groupBipartitionEquiv cutoffGroupSeparable restrictedTotientSum localWindow localCenteredSignal localCrossMoment normalizedLocalCovariance localCovarianceCoefficient localVariance localCorrelation classicalCorrelationCoefficient localRate classicalRateConstant localCommonPeriod optimalLocalWindow restrictedTotientRatioLimit restrictedTotientRatioErrorConstant physicalCorrelationExpectation physicalCoherenceExpectation physicalCorrelationRateConstant physicalPrimePurity physicalPrimeLinearEntropy physicalPrimeReducedEntry; do
          printf '#print TruncatedSieveFluxAQCComparator.%s\n' "$definition"
        done
      } > "$audit"
      if lake env lean "$audit" > "$audit_dir/$module_name.txt" 2>&1; then
        :
      else
        cat "$audit_dir/$module_name.txt" >&2
      fi
    done
    echo "Difference in elaborated definitions (Challenge vs Solution):"
    diff -u "$audit_dir/AQCChallenge.txt" "$audit_dir/AQCSolution.txt" || true
  elif [ "$config_source" = palomar/theorem-02/comparator.json ]; then
    audit=$(mktemp ./ComparatorAuditXXXXXX.lean)
    audit_dir=$(mktemp -d)
    trap 'rm -f "$config" "$audit"; rm -rf "$audit_dir"' EXIT
    for module_name in OscillationChallenge OscillationSolution; do
      {
        printf 'module\n\nimport all %s\n\n' "$module_name"
        printf '%s\n' 'set_option pp.all true' 'set_option pp.universes true'
        for definition in moebiusReal roundingError empiricalErrorMean empiricalSecondMoment canonicalVariance averagedRemainder; do
          printf '#print TruncatedSieveFluxOscillationComparator.%s\n' "$definition"
        done
      } > "$audit"
      echo "Elaborated definitions: $module_name"
      if lake env lean "$audit" > "$audit_dir/$module_name.txt" 2>&1; then
        cat "$audit_dir/$module_name.txt"
      else
        cat "$audit_dir/$module_name.txt" >&2
      fi
    done
    echo "Difference in elaborated definitions (Challenge vs Solution):"
    diff -u "$audit_dir/OscillationChallenge.txt" "$audit_dir/OscillationSolution.txt" || true
  fi
  exit "$status"
fi
