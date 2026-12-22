#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

export PATH="${ELAN_HOME:-$HOME/.elan}/bin:$PATH"
export PYTHONDONTWRITEBYTECODE=1
export GIT_OPTIONAL_LOCKS=0
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"

echo "== checking deterministic regeneration of Base40000.lean and UnitClasses663.lean (scripts/gen_tables.py --check)"
python3 -I -B scripts/gen_tables.py --check

echo "== checking that Challenge.lean copies the definitions word for word and states what Solution.lean proves (scripts/check_statements.py)"
python3 -I -B scripts/check_statements.py

tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT

if [ ! -d ".lake/packages/mathlib/.lake/build" ]; then
  echo "== fetching Mathlib build cache"
  lake exe cache get || echo "(cache fetch unavailable; building from source)"
fi

echo "== elaborating Challenge.lean (fourteen deliberate statement holes checked by #guard_msgs)"
rc=0
lake env lean Challenge.lean > "$tmp/challenge.log" 2>&1 || rc=$?
cat "$tmp/challenge.log"
[ "$rc" -eq 0 ] || { echo "FAIL: Challenge.lean did not elaborate (exit $rc)"; exit 1; }
if grep -Eq "error|warning" "$tmp/challenge.log"; then
  echo "FAIL: unexpected diagnostics in Challenge.lean"
  exit 1
fi
echo "PASS: Challenge.lean elaborates with exactly the fourteen statement holes"

echo "== building Lean modules (sequential targets)"
for mod in Erdos471.Defs Erdos471.Primality Erdos471.Base40000 Erdos471.UnitClasses663 Erdos471.CRTReduction Erdos471.UlamSeed Erdos471.HelfgottBridge Erdos471.ProthCover Erdos471 Solution; do
  LEAN_NUM_THREADS="$LEAN_NUM_THREADS" lake build "$mod"
done

echo "== running kernel statement and axiom check (scripts/check_axioms.lean)"
rc=0
lake env lean scripts/check_axioms.lean > "$tmp/axioms.log" 2>&1 || rc=$?
cat "$tmp/axioms.log"
[ "$rc" -eq 0 ] || { echo "FAIL: scripts/check_axioms.lean failed (exit $rc)"; exit 1; }
if grep -E "error|warning|sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler" "$tmp/axioms.log" | grep -q .; then
  echo "FAIL: unexpected diagnostic or non-standard axiom in scripts/check_axioms.lean"
  exit 1
fi
echo "PASS: scripts/check_axioms.lean kernel-checked all fourteen headline statements on standard axioms only"

echo "== running Lean 4 gate (source scan, leanchecker kernel replay, out-of-band axiom audit)"
python3 -B scripts/lean_gate.py \
  --root "$PWD" \
  --module Erdos471 \
  --module Erdos471.Defs \
  --module Erdos471.Primality \
  --module Erdos471.Base40000 \
  --module Erdos471.UnitClasses663 \
  --module Erdos471.CRTReduction \
  --module Erdos471.UlamSeed \
  --module Erdos471.HelfgottBridge \
  --module Erdos471.ProthCover \
  --module Solution \
  --theorem Erdos471.subset_step \
  --theorem Erdos471.stage_one_exact_thm \
  --theorem Erdos471.stage_monotone_thm \
  --theorem Erdos471.mem_stage_mono \
  --theorem Erdos471.mem_stage_of_distinct_prime_sum_thm \
  --theorem Erdos471.stage_ulam_invariant \
  --theorem Erdos471.excluded_primes_thm \
  --theorem Erdos471.noOddDiv_sound \
  --theorem Erdos471.isPrimeSmall_sound \
  --theorem Erdos471.noOddDiv_complete \
  --theorem Erdos471.isPrimeSmall_complete \
  --theorem Erdos471.memNat_sound \
  --theorem Erdos471.seedList_in_stage \
  --theorem Erdos471.checkChain_sound \
  --theorem Erdos471.smallTable_ok \
  --theorem Erdos471.smallTable_len \
  --theorem Erdos471.smallMembers_in_stage \
  --theorem Erdos471.checkSmallUpTo_sound \
  --theorem Erdos471.smallMembers_complete_ok \
  --theorem Erdos471.checkEvenPairs_sound \
  --theorem Erdos471.checkEvenPairChunks_sound \
  --theorem Erdos471.evenPairChunks_ok \
  --theorem Erdos471.evenPairChunks_len \
  --theorem Erdos471.even_pair_sum_22_672 \
  --theorem Erdos471.checkLadderFrom_cover \
  --theorem Erdos471.ladderTail_ok \
  --theorem Erdos471.ladderTail_len \
  --theorem Erdos471.base_40000_complete_aux \
  --theorem Erdos471.base_40000_complete_thm \
  --theorem Erdos471.checkReps663_sound \
  --theorem Erdos471.checkReps663Chunks_sound \
  --theorem Erdos471.reps663Chunks_ok \
  --theorem Erdos471.reps663Chunks_len \
  --theorem Erdos471.unit_classes_663_thm \
  --theorem Erdos471.prime_dvd_663 \
  --theorem Erdos471.coprime_mul_443_mod_663 \
  --theorem Erdos471.not_prime_of_mod_zero \
  --theorem Erdos471.crt_mod_facts \
  --theorem Erdos471.ne_of_add_mod_zero \
  --theorem Erdos471.ne_of_double_mod13 \
  --theorem Erdos471.ne_of_sub_two_mod3 \
  --theorem Erdos471.crt_goldbach_step \
  --theorem Erdos471.crt_goldbach_reduction_thm \
  --theorem Erdos471.all_eligible_primes_conditional \
  --theorem Erdos471.exists_finset_large_primes \
  --theorem Erdos471.erdos_471_ulam_seed_conditional_thm \
  --theorem Erdos471.stage_one_exact \
  --theorem Erdos471.excluded_primes \
  --theorem Erdos471.stage_monotone \
  --theorem Erdos471.mem_stage_of_distinct_prime_sum \
  --theorem Erdos471.base_40000_complete \
  --theorem Erdos471.unit_classes_663 \
  --theorem Erdos471.crt_goldbach_reduction \
  --theorem Erdos471.erdos_471_ulam_seed_conditional \
  --theorem Erdos471.distinct_outside_2_13_17_of_odd_triple_count_thm \
  --theorem Erdos471.crt_high_step_mod_221_thm \
  --theorem Erdos471.erdos_471_ulam_seed_from_published_interfaces_thm \
  --theorem Erdos471.distinct_outside_2_13_17_of_odd_triple_count \
  --theorem Erdos471.crt_high_step_mod_221 \
  --theorem Erdos471.erdos_471_ulam_seed_from_published_interfaces \
  --theorem Erdos471.proth_rung_step_mod_39_thm \
  --theorem Erdos471.proth_rung_step_mod_39 \
  --theorem Erdos471.proth_rung_step_mod_51_thm \
  --theorem Erdos471.proth_rung_step_mod_51 \
  --theorem Erdos471.erdos_471_ulam_seed_from_proth_ladder_28_thm \
  --theorem Erdos471.erdos_471_ulam_seed_from_proth_ladder_28

echo "RESULT: PASS"
