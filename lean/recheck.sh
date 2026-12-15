#!/bin/sh
# Run in an environment with Lean and the matching mathlib build on LEAN_PATH.
set -eu
cd "$(dirname "$0")"
export LEAN_NUM_THREADS=1
destination="$(mktemp -d)"
trap 'rm -rf "$destination"' EXIT
export LEAN_PATH="$destination:${LEAN_PATH:-}"
nice -n 17 lean --version
for f in BHCoordinates BHTrace BHPowers BHFinite BHParameters BHDivision BHCounterexample BHCoefficients BHSupport BHEntries BHRecover BHStrong BHLags BHClassification BHBlock BHNormal BHNorm BHAdjoint BHData BHModel BHAction BHCharacter BHClasses BHSplitting BHBorder BHAdjCard BHRepresentatives BHResidues BHCountSums BHClassSets BHCatalogue BHTotals BHFixedTotals BHExamples; do
    nice -n 17 lean -DwarningAsError=true -o "$destination/$f.olean" "$f.lean"
done
if [ "${1:-}" = "export" ]; then
  EXPORT="$destination/paired.export"
  nice -n 17 leanexport BHExamples -- \
    BH.presentation_iso_iff BH.presentation_strong_iff BH.bh_class_split \
    BH.bh_class_totals \
    BH.bh_fixed_totals BH.galois_field_counts BH.fixed_counts_6561 BH.aggregate_counts_6561 BH.aggregate_counts_729 \
    BH.bh_isotopy_iff BH.bh_strong_iff BH.bh_linear_necessity \
    BH.not_feng_li_6561 BH.counterexample_6561 BH.counterexample_family \
    BH.finite_complement_all BH.bh_presemifield BH.coordinate_isotopy \
    $(cat export-primitives.txt) > "$EXPORT"
  for program in con-ron con-leche;do
    nice -n 17 "$program" --jobs=1 --verified "$EXPORT"
  done
  python3 -BS - "$EXPORT" "$destination/export.json" <<'PY'
import json,sys
with open(sys.argv[2],'w')as f:
    json.dump(dict(use_stdin=False,export_file_path=sys.argv[1],
                   permitted_axioms=["propext","Quot.sound","Classical.choice"],
                   unpermitted_axiom_hard_error=True,num_threads=1,
                   nat_extension=True,string_extension=True),f)
PY
  nice -n 17 nanoda_bin "$destination/export.json"
  printf '%s\n' 'nanoda_bin completed successfully with the three-axiom allowlist.'
fi
