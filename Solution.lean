module

public import Erdos471

/-!
# Solution: Erdős Problem #471 — Ulam's Seed Base, CRT Reduction, and Conditional Closure

Proves the fourteen headline declarations stated in `Challenge.lean` by delegating each one to its
corresponding backing declaration in the `Erdos471` modules.
-/

@[expose] public section

namespace Erdos471

/-- Proved from `stage_one_exact_thm` (`Erdos471/Defs.lean`); statement matches `Challenge.lean`. -/
theorem stage_one_exact :
    stage {3, 5, 7, 11} 1 = {3, 5, 7, 11, 19, 23} :=
  stage_one_exact_thm

/-- Proved from `excluded_primes_thm` (`Erdos471/Defs.lean`); statement matches `Challenge.lean`. -/
theorem excluded_primes :
    ∀ i : ℕ, 2 ∉ stage {3, 5, 7, 11} i ∧ 13 ∉ stage {3, 5, 7, 11} i ∧ 17 ∉ stage {3, 5, 7, 11} i :=
  excluded_primes_thm

/-- Proved from `stage_monotone_thm` (`Erdos471/Defs.lean`); statement matches `Challenge.lean`. -/
theorem stage_monotone (Q : Finset ℕ) (i j : ℕ) (h : i ≤ j) :
    stage Q i ⊆ stage Q j :=
  stage_monotone_thm Q i j h

/-- Proved from `mem_stage_of_distinct_prime_sum_thm` (`Erdos471/Defs.lean`); statement matches `Challenge.lean`. -/
theorem mem_stage_of_distinct_prime_sum (Q : Finset ℕ) (i a b c p : ℕ)
    (ha : a ∈ stage Q i) (hb : b ∈ stage Q i) (hc : c ∈ stage Q i)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hp : Nat.Prime p) (hsum : p = a + b + c) :
    p ∈ stage Q (i + 1) :=
  mem_stage_of_distinct_prime_sum_thm Q i a b c p ha hb hc hab hac hbc hp hsum

/-- Proved from `base_40000_complete_thm` (`Erdos471/Base40000.lean`); statement matches `Challenge.lean`. -/
theorem base_40000_complete :
    ∀ p : ℕ, p ≤ 40000 → Nat.Prime p → p ≠ 2 → p ≠ 13 → p ≠ 17 →
      p ∈ stage {3, 5, 7, 11} p ∧ p ∈ stage {3, 5, 7, 11} 40000 :=
  base_40000_complete_thm

/-- Proved from `unit_classes_663_thm` (`Erdos471/UnitClasses663.lean`); statement matches `Challenge.lean`. -/
theorem unit_classes_663 :
    ∀ r : ℕ, r < 663 → Nat.Coprime r 663 →
      ∃ a : ℕ, 3 < a ∧ a ≤ 19000 ∧ Nat.Prime a ∧ a % 663 = r ∧
        a ∈ stage {3, 5, 7, 11} a :=
  unit_classes_663_thm

/-- Proved from `crt_goldbach_reduction_thm` (`Erdos471/CRTReduction.lean`); statement matches `Challenge.lean`. -/
theorem crt_goldbach_reduction (D : ℕ)
    (h_goldbach : ∀ d : ℕ, 21000 < d → d < D → Even d →
      ∃ r s : ℕ, Nat.Prime r ∧ Nat.Prime s ∧ r + s = d) :
    ∀ p : ℕ, p ≤ D → Nat.Prime p → p ≠ 2 → p ≠ 13 → p ≠ 17 →
      p ∈ stage {3, 5, 7, 11} p ∧ p ∈ stage {3, 5, 7, 11} D :=
  crt_goldbach_reduction_thm D h_goldbach

/-- Proved from `erdos_471_ulam_seed_conditional_thm` (`Erdos471/UlamSeed.lean`); statement matches `Challenge.lean`. -/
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
    ∀ B : ℕ, ∃ i : ℕ, B < (stage {3, 5, 7, 11} i).card :=
  erdos_471_ulam_seed_conditional_thm h_goldbach h_ternary

/-- Proved by `distinct_outside_2_13_17_of_odd_triple_count_thm` in `Erdos471/HelfgottBridge.lean`. -/
theorem distinct_outside_2_13_17_of_odd_triple_count (N : ℕ)
    (hcard : 9 * N < (oddPrimeTriples N).card) :
    ∃ a b c : ℕ, Nat.Prime a ∧ Nat.Prime b ∧ Nat.Prime c ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      a ≠ 2 ∧ a ≠ 13 ∧ a ≠ 17 ∧
      b ≠ 2 ∧ b ≠ 13 ∧ b ≠ 17 ∧
      c ≠ 2 ∧ c ≠ 13 ∧ c ≠ 17 ∧
      a + b + c = N :=
  distinct_outside_2_13_17_of_odd_triple_count_thm N hcard

/-- Proved by `crt_high_step_mod_221_thm` in `Erdos471/HelfgottBridge.lean`. -/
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
      a + r + s = N :=
  crt_high_step_mod_221_thm h_goldbach hN_prime hN_gt hD_ge h_ap

/-- Proved by `erdos_471_ulam_seed_from_published_interfaces_thm` in `Erdos471/HelfgottBridge.lean`. -/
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
    ∀ B : ℕ, ∃ i : ℕ, B < (stage {3, 5, 7, 11} i).card :=
  erdos_471_ulam_seed_from_published_interfaces_thm h_goldbach h_ap_221 h_mid_window h_helfgott_count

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
      p + r + s = N :=
  proth_rung_step_mod_39_thm h_goldbach_min hN_prime hN_gt ha_prime ha_lo ha_hi hN3 ha3 ha13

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
      p + r + s = N :=
  proth_rung_step_mod_51_thm h_goldbach_min hN_prime hN_gt ha_prime ha_lo ha_hi hN3 ha3 ha17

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
    ∀ B : ℕ, ∃ i : ℕ, B < (stage {3, 5, 7, 11} i).card :=
  erdos_471_ulam_seed_from_proth_ladder_28_thm h_goldbach_min h_ap_221 h_proth_ladder h_helfgott_count

end Erdos471

end
