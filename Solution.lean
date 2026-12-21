module

public import Erdos471

/-!
# Solution: Erdős Problem #471 — Ulam's Seed Base, CRT Reduction, and Conditional Closure

Proves the eight headline declarations stated in `Challenge.lean` by delegating each one to its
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

end Erdos471

end
