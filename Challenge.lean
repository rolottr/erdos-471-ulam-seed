module

public import Mathlib.Data.Finset.Lattice.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Nat.Prime.Basic

/-!
# Challenge: Erdős Problem #471 — Ulam's Seed Base, CRT Reduction, and Conditional Closure

[Erdős Problem #471](https://www.erdosproblems.com/471) asks whether there exists a finite set of
primes $Q = Q_0$ whose iterated distinct-triple prime sums $Q_{i+1} = \mathrm{step}(Q_i)$ grow
without bound, and in particular whether Ulam's seed $Q_0 = \{3, 5, 7, 11\}$ grows without bound
(`Erdos471.erdos_471.variants.ulam_seed` in
[`FormalConjectures/ErdosProblems/471.lean`](https://github.com/google-deepmind/formal-conjectures/blob/e688457d92e4b8e29c5b1d9929df72c01d00191a/FormalConjectures/ErdosProblems/471.lean),
commit `e688457d92e4b8e29c5b1d9929df72c01d00191a`).

This file states the fourteen headline results of the repository; each is left as a `sorry` here and
proved in `Solution.lean`. The definitions `Erdos471.step` and `Erdos471.stage` are copied word for
word from `Erdos471/Defs.lean` (and from `FormalConjectures/ErdosProblems/471.lean`), so that this
file depends on Mathlib only.

| Declaration | Scope |
|---|---|
| `Erdos471.stage_one_exact` | Unconditional: `stage {3, 5, 7, 11} 1 = {3, 5, 7, 11, 19, 23}` |
| `Erdos471.excluded_primes` | Unconditional: `2, 13, 17` never enter `stage {3, 5, 7, 11} i` |
| `Erdos471.stage_monotone` | Unconditional: `i ≤ j → stage Q i ⊆ stage Q j` |
| `Erdos471.mem_stage_of_distinct_prime_sum` | Unconditional: distinct-triple prime sum step into `stage Q (i + 1)` |
| `Erdos471.base_40000_complete` | Unconditional: every prime `p ≤ 40000` outside `{2, 13, 17}` lies in `stage {3, 5, 7, 11} p` and `stage {3, 5, 7, 11} 40000` |
| `Erdos471.unit_classes_663` | Unconditional: all `384` unit residue classes modulo `663` have prime reps in `(3, 19000]` inside `stage {3, 5, 7, 11} a` |
| `Erdos471.crt_goldbach_reduction` | Unconditional reduction: bare even Goldbach on `(21000, D)` covers all eligible primes `p ≤ D` |
| `Erdos471.erdos_471_ulam_seed_conditional` | Conditional closure of `erdos_471.variants.ulam_seed` from bare even Goldbach on `(21000, 4 * 10 ^ 18)` and ternary prime representations above `4 * 10 ^ 18` |
| `Erdos471.distinct_outside_2_13_17_of_odd_triple_count` | Extract a valid triple from more than `9 * N` ordered odd-prime triples |
| `Erdos471.crt_high_step_mod_221` | Combine a progression prime with bare Goldbach |
| `Erdos471.erdos_471_ulam_seed_from_published_interfaces` | Conditional closure from four explicit inputs |
| `Erdos471.proth_rung_step_mod_39` | A rung modulo 39 for primes congruent to 1 modulo 3 |
| `Erdos471.proth_rung_step_mod_51` | A rung modulo 51 for primes congruent to 2 modulo 3 |
| `Erdos471.erdos_471_ulam_seed_from_proth_ladder_28` | Conditional closure from 28 ladder classes and the three published inputs |

The new counting definition is copied from `Erdos471/HelfgottBridge.lean`.
All external number-theoretic inputs are explicit theorem parameters.
-/

@[expose] public section

namespace Erdos471

/-- Retain Q and adjoin prime sums of three pairwise distinct members of Q. -/
def step (Q : Finset ℕ) : Finset ℕ :=
  Q ∪ ((((Q.product Q).product Q).filter fun t =>
    t.1.1 ≠ t.1.2 ∧ t.1.1 ≠ t.2 ∧ t.1.2 ≠ t.2 ∧
      Nat.Prime (t.1.1 + t.1.2 + t.2)).image fun t => t.1.1 + t.1.2 + t.2)

/-- The index starts at zero, exactly as in the source. -/
def stage (Q : Finset ℕ) : ℕ → Finset ℕ
  | 0 => Q
  | i + 1 => step (stage Q i)

/-- Ordered triples of odd primes summing to `N`, with repetitions allowed. -/
def oddPrimeTriples (N : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.range N ×ˢ (Finset.range N ×ˢ Finset.range N)).filter fun t =>
    Nat.Prime t.1 ∧ t.1 ≠ 2 ∧
    Nat.Prime t.2.1 ∧ t.2.1 ≠ 2 ∧
    Nat.Prime t.2.2 ∧ t.2.2 ≠ 2 ∧
    t.1 + t.2.1 + t.2.2 = N

/-- warning: declaration uses `sorry` -/
#guard_msgs in
/-- The statement of `stage_one_exact_thm` (`Erdos471/Defs.lean`), copied word for word. -/
theorem stage_one_exact :
    stage {3, 5, 7, 11} 1 = {3, 5, 7, 11, 19, 23} := by
  sorry

/-- warning: declaration uses `sorry` -/
#guard_msgs in
/-- The statement of `excluded_primes_thm` (`Erdos471/Defs.lean`), copied word for word. -/
theorem excluded_primes :
    ∀ i : ℕ, 2 ∉ stage {3, 5, 7, 11} i ∧ 13 ∉ stage {3, 5, 7, 11} i ∧ 17 ∉ stage {3, 5, 7, 11} i := by
  sorry

/-- warning: declaration uses `sorry` -/
#guard_msgs in
/-- The statement of `stage_monotone_thm` (`Erdos471/Defs.lean`), copied word for word. -/
theorem stage_monotone (Q : Finset ℕ) (i j : ℕ) (h : i ≤ j) :
    stage Q i ⊆ stage Q j := by
  sorry

/-- warning: declaration uses `sorry` -/
#guard_msgs in
/-- The statement of `mem_stage_of_distinct_prime_sum_thm` (`Erdos471/Defs.lean`), copied word for word. -/
theorem mem_stage_of_distinct_prime_sum (Q : Finset ℕ) (i a b c p : ℕ)
    (ha : a ∈ stage Q i) (hb : b ∈ stage Q i) (hc : c ∈ stage Q i)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hp : Nat.Prime p) (hsum : p = a + b + c) :
    p ∈ stage Q (i + 1) := by
  sorry

/-- warning: declaration uses `sorry` -/
#guard_msgs in
/-- The statement of `base_40000_complete_thm` (`Erdos471/Base40000.lean`), copied word for word. -/
theorem base_40000_complete :
    ∀ p : ℕ, p ≤ 40000 → Nat.Prime p → p ≠ 2 → p ≠ 13 → p ≠ 17 →
      p ∈ stage {3, 5, 7, 11} p ∧ p ∈ stage {3, 5, 7, 11} 40000 := by
  sorry

/-- warning: declaration uses `sorry` -/
#guard_msgs in
/-- The statement of `unit_classes_663_thm` (`Erdos471/UnitClasses663.lean`), copied word for word. -/
theorem unit_classes_663 :
    ∀ r : ℕ, r < 663 → Nat.Coprime r 663 →
      ∃ a : ℕ, 3 < a ∧ a ≤ 19000 ∧ Nat.Prime a ∧ a % 663 = r ∧
        a ∈ stage {3, 5, 7, 11} a := by
  sorry

/-- warning: declaration uses `sorry` -/
#guard_msgs in
/-- The statement of `crt_goldbach_reduction_thm` (`Erdos471/CRTReduction.lean`), copied word for word. -/
theorem crt_goldbach_reduction (D : ℕ)
    (h_goldbach : ∀ d : ℕ, 21000 < d → d < D → Even d →
      ∃ r s : ℕ, Nat.Prime r ∧ Nat.Prime s ∧ r + s = d) :
    ∀ p : ℕ, p ≤ D → Nat.Prime p → p ≠ 2 → p ≠ 13 → p ≠ 17 →
      p ∈ stage {3, 5, 7, 11} p ∧ p ∈ stage {3, 5, 7, 11} D := by
  sorry

/-- warning: declaration uses `sorry` -/
#guard_msgs in
/-- The statement of `erdos_471_ulam_seed_conditional_thm` (`Erdos471/UlamSeed.lean`), copied word for word. -/
theorem erdos_471_ulam_seed_conditional
    (h_goldbach : ∀ d : ℕ, 21000 < d → d < 4 * 10 ^ 18 → Even d →
      ∃ r s : ℕ, Nat.Prime r ∧ Nat.Prime s ∧ r + s = d)
    (h_ternary : ∀ N : ℕ, 4 * 10 ^ 18 < N → Nat.Prime N →
      ∃ a b c : ℕ, Nat.Prime a ∧ Nat.Prime b ∧ Nat.Prime c ∧
        a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        a ≠ 2 ∧ a ≠ 13 ∧ a ≠ 17 ∧
        b ≠ 2 ∧ b ≠ 13 ∧ b ≠ 17 ∧
        c ≠ 2 ∧ c ≠ 13 ∧ c ≠ 17 ∧
        a + b + c = N) :
    ∀ B : ℕ, ∃ i : ℕ, B < (stage {3, 5, 7, 11} i).card := by
  sorry

/-- warning: declaration uses `sorry` -/
#guard_msgs in
/-- Statement of `distinct_outside_2_13_17_of_odd_triple_count_thm` in `Erdos471/HelfgottBridge.lean`. -/
theorem distinct_outside_2_13_17_of_odd_triple_count (N : ℕ)
    (hcard : 9 * N < (oddPrimeTriples N).card) :
    ∃ a b c : ℕ, Nat.Prime a ∧ Nat.Prime b ∧ Nat.Prime c ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      a ≠ 2 ∧ a ≠ 13 ∧ a ≠ 17 ∧
      b ≠ 2 ∧ b ≠ 13 ∧ b ≠ 17 ∧
      c ≠ 2 ∧ c ≠ 13 ∧ c ≠ 17 ∧
      a + b + c = N := by
  sorry

/-- warning: declaration uses `sorry` -/
#guard_msgs in
/-- Statement of `crt_high_step_mod_221_thm` in `Erdos471/HelfgottBridge.lean`. -/
theorem crt_high_step_mod_221 {D N : ℕ}
    (h_goldbach : ∀ d : ℕ, 34 < d → d < D → Even d →
      ∃ r s : ℕ, Nat.Prime r ∧ Nat.Prime s ∧ r + s = d)
    (hN_prime : Nat.Prime N) (hN_gt : D < N) (hD_ge : 35 ≤ D)
    (h_ap : ∃ a : ℕ, Nat.Prime a ∧ max (N - D) (N / 2) < a ∧
      a ≤ N - 35 ∧ a % 221 = N % 221) :
    ∃ a r s : ℕ, Nat.Prime a ∧ Nat.Prime r ∧ Nat.Prime s ∧
      a ≠ r ∧ a ≠ s ∧ r ≠ s ∧
      a ≠ 2 ∧ a ≠ 13 ∧ a ≠ 17 ∧
      r ≠ 2 ∧ r ≠ 13 ∧ r ≠ 17 ∧
      s ≠ 2 ∧ s ≠ 13 ∧ s ≠ 17 ∧
      a + r + s = N := by
  sorry

/-- warning: declaration uses `sorry` -/
#guard_msgs in
/-- Statement of `erdos_471_ulam_seed_from_published_interfaces_thm` in `Erdos471/HelfgottBridge.lean`. -/
theorem erdos_471_ulam_seed_from_published_interfaces
    (h_goldbach : ∀ d : ℕ, 34 < d → d < 4 * 10 ^ 18 → Even d →
      ∃ r s : ℕ, Nat.Prime r ∧ Nat.Prime s ∧ r + s = d)
    (h_ap_221 : ∀ N : ℕ, 4 * 10 ^ 18 < N → N ≤ 415 * 10 ^ 18 → Nat.Prime N →
      ∃ a : ℕ, Nat.Prime a ∧ max (N - 4 * 10 ^ 18) (N / 2) < a ∧
        a ≤ N - 35 ∧ a % 221 = N % 221)
    (h_mid_window : ∀ N : ℕ, 415 * 10 ^ 18 < N → N < 10 ^ 27 → Nat.Prime N →
      ∃ a b c : ℕ, Nat.Prime a ∧ Nat.Prime b ∧ Nat.Prime c ∧
        a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        a ≠ 2 ∧ a ≠ 13 ∧ a ≠ 17 ∧
        b ≠ 2 ∧ b ≠ 13 ∧ b ≠ 17 ∧
        c ≠ 2 ∧ c ≠ 13 ∧ c ≠ 17 ∧
        a + b + c = N)
    (h_helfgott_count : ∀ N : ℕ, 10 ^ 27 ≤ N → Odd N → 9 * N < (oddPrimeTriples N).card) :
    ∀ B : ℕ, ∃ i : ℕ, B < (stage {3, 5, 7, 11} i).card := by
  sorry

/-- warning: declaration uses `sorry` -/
#guard_msgs in
/-- A rung modulo 39 for primes congruent to 1 modulo 3. -/
theorem proth_rung_step_mod_39 {N a : ℕ}
    (h_goldbach_min : ∀ d : ℕ, 20000 ≤ d → d ≤ 4 * 10 ^ 18 → Even d →
      ∃ r s : ℕ, Nat.Prime r ∧ Nat.Prime s ∧ r ≤ 9781 ∧ r + s = d)
    (hN_prime : Nat.Prime N) (hN_gt : 415 * 10 ^ 18 < N)
    (ha_prime : Nat.Prime a) (ha_lo : 20000 < N - a) (ha_hi : N - a ≤ 4 * 10 ^ 18)
    (hN3 : N % 3 = 1) (ha3 : a % 3 = 2) (ha13 : a % 13 = N % 13) :
    ∃ p r s : ℕ, Nat.Prime p ∧ Nat.Prime r ∧ Nat.Prime s ∧
      p ≠ r ∧ p ≠ s ∧ r ≠ s ∧
      p ≠ 2 ∧ p ≠ 13 ∧ p ≠ 17 ∧
      r ≠ 2 ∧ r ≠ 13 ∧ r ≠ 17 ∧
      s ≠ 2 ∧ s ≠ 13 ∧ s ≠ 17 ∧
      p + r + s = N := by
  sorry

/-- warning: declaration uses `sorry` -/
#guard_msgs in
/-- A rung modulo 51 for primes congruent to 2 modulo 3. -/
theorem proth_rung_step_mod_51 {N a : ℕ}
    (h_goldbach_min : ∀ d : ℕ, 20000 ≤ d → d ≤ 4 * 10 ^ 18 → Even d →
      ∃ r s : ℕ, Nat.Prime r ∧ Nat.Prime s ∧ r ≤ 9781 ∧ r + s = d)
    (hN_prime : Nat.Prime N) (hN_gt : 415 * 10 ^ 18 < N)
    (ha_prime : Nat.Prime a) (ha_lo : 20000 < N - a) (ha_hi : N - a ≤ 4 * 10 ^ 18)
    (hN3 : N % 3 = 2) (ha3 : a % 3 = 1) (ha17 : a % 17 = N % 17) :
    ∃ p r s : ℕ, Nat.Prime p ∧ Nat.Prime r ∧ Nat.Prime s ∧
      p ≠ r ∧ p ≠ s ∧ r ≠ s ∧
      p ≠ 2 ∧ p ≠ 13 ∧ p ≠ 17 ∧
      r ≠ 2 ∧ r ≠ 13 ∧ r ≠ 17 ∧
      s ≠ 2 ∧ s ≠ 13 ∧ s ≠ 17 ∧
      p + r + s = N := by
  sorry

/-- warning: declaration uses `sorry` -/
#guard_msgs in
/-- Conditional closure from 28 ladder classes and the three published inputs. -/
theorem erdos_471_ulam_seed_from_proth_ladder_28
    (h_goldbach_min : ∀ d : ℕ, 34 < d → d ≤ 4 * 10 ^ 18 → Even d →
      ∃ r s : ℕ, Nat.Prime r ∧ Nat.Prime s ∧ (20000 ≤ d → r ≤ 9781) ∧ r + s = d)
    (h_ap_221 : ∀ N : ℕ, 4 * 10 ^ 18 < N → N ≤ 415 * 10 ^ 18 → Nat.Prime N →
      ∃ a : ℕ, Nat.Prime a ∧ max (N - 4 * 10 ^ 18) (N / 2) < a ∧
        a ≤ N - 35 ∧ a % 221 = N % 221)
    (h_proth_ladder : ∀ N : ℕ, 415 * 10 ^ 18 < N → N < 10 ^ 27 →
      (∀ r : ℕ, 0 < r → r < 13 → ∃ a : ℕ, Nat.Prime a ∧
        20000 < N - a ∧ N - a ≤ 4 * 10 ^ 18 ∧ a % 3 = 2 ∧ a % 13 = r) ∧
      (∀ r : ℕ, 0 < r → r < 17 → ∃ a : ℕ, Nat.Prime a ∧
        20000 < N - a ∧ N - a ≤ 4 * 10 ^ 18 ∧ a % 3 = 1 ∧ a % 17 = r))
    (h_helfgott_count : ∀ N : ℕ, 10 ^ 27 ≤ N → Odd N → 9 * N < (oddPrimeTriples N).card) :
    ∀ B : ℕ, ∃ i : ℕ, B < (stage {3, 5, 7, 11} i).card := by
  sorry

end Erdos471

end
