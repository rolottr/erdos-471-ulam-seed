module

public import Erdos471.CRTReduction
public import Mathlib.Data.Nat.Prime.Infinite

/-!
# Conditional Unbounded Stage Growth for Ulam's Seed

Combines the unconditional base through `40000`, the algebraic CRT reduction through
`D = 4 * 10 ^ 18` under bare bounded even Goldbach (`h_goldbach`), strong induction under the
ternary prime representation hypothesis above `D` (`h_ternary`), and Euclid's infinitude of primes
to establish the exact target statement `∀ B : ℕ, ∃ i : ℕ, B < (stage {3, 5, 7, 11} i).card`
matching `Erdos471.erdos_471.variants.ulam_seed`.
-/

@[expose] public section

namespace Erdos471

/-- Under `h_goldbach` and `h_ternary`, every prime outside `{2, 13, 17}` enters `stage {3, 5, 7, 11} p`. -/
theorem all_eligible_primes_conditional
    (h_goldbach : ∀ d : ℕ, 21000 < d → d < 4 * 10 ^ 18 → Even d →
      ∃ r s : ℕ, Nat.Prime r ∧ Nat.Prime s ∧ r + s = d)
    (h_ternary : ∀ N : ℕ, 4 * 10 ^ 18 < N → Nat.Prime N →
      ∃ a b c : ℕ, Nat.Prime a ∧ Nat.Prime b ∧ Nat.Prime c ∧
        a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        a ≠ 2 ∧ a ≠ 13 ∧ a ≠ 17 ∧
        b ≠ 2 ∧ b ≠ 13 ∧ b ≠ 17 ∧
        c ≠ 2 ∧ c ≠ 13 ∧ c ≠ 17 ∧
        a + b + c = N) :
    ∀ p : ℕ, Nat.Prime p → p ≠ 2 → p ≠ 13 → p ≠ 17 → p ∈ stage {3, 5, 7, 11} p := by
  intro p
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    intro hp h2 h13 h17
    rcases le_or_gt p (4 * 10 ^ 18) with hle | hgt
    · exact (crt_goldbach_reduction_thm (4 * 10 ^ 18) h_goldbach p hle hp h2 h13 h17).1
    · obtain ⟨a, b, c, ha_p, hb_p, hc_p, hab, hac, hbc,
        ha2, ha13, ha17, hb2, hb13, hb17, hc2, hc13, hc17, hsum⟩ := h_ternary p hgt hp
      have ha2_le : 2 ≤ a := ha_p.two_le
      have hb2_le : 2 ≤ b := hb_p.two_le
      have hc2_le : 2 ≤ c := hc_p.two_le
      have ha_self := ih a (by omega) ha_p ha2 ha13 ha17
      have hb_self := ih b (by omega) hb_p hb2 hb13 hb17
      have hc_self := ih c (by omega) hc_p hc2 hc13 hc17
      have ha_pm1 : a ∈ stage {3, 5, 7, 11} (p - 1) := mem_stage_mono (by omega) ha_self
      have hb_pm1 : b ∈ stage {3, 5, 7, 11} (p - 1) := mem_stage_mono (by omega) hb_self
      have hc_pm1 : c ∈ stage {3, 5, 7, 11} (p - 1) := mem_stage_mono (by omega) hc_self
      have h1 := mem_stage_of_distinct_prime_sum_thm {3, 5, 7, 11} (p - 1) a b c p
        ha_pm1 hb_pm1 hc_pm1 hab hac hbc hp hsum.symm
      have heq : p - 1 + 1 = p := by omega
      rw [heq] at h1
      exact h1

/-- For every `n : ℕ`, there is a finite set of `n` distinct primes strictly greater than `17`, bounded above by some `M`. -/
theorem exists_finset_large_primes (n : ℕ) :
    ∃ (S : Finset ℕ) (M : ℕ), S.card = n ∧ ∀ p ∈ S, Nat.Prime p ∧ 17 < p ∧ p ≤ M := by
  induction n with
  | zero =>
    exact ⟨∅, 17, Finset.card_empty, fun _ h => (Finset.notMem_empty _ h).elim⟩
  | succ n ih =>
    rcases ih with ⟨S, M, hcard, hS⟩
    obtain ⟨q, hqm, hq⟩ := Nat.exists_infinite_primes (max (M + 1) 18)
    have hq_not_mem : q ∉ S := by
      intro hqS
      have hle := (hS q hqS).2.2
      omega
    refine ⟨insert q S, q, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hq_not_mem, hcard]
    · intro p hp
      rw [Finset.mem_insert] at hp
      rcases hp with rfl | hpS
      · exact ⟨hq, by omega, Nat.le_refl p⟩
      · have h := hS p hpS
        exact ⟨h.1, h.2.1, by omega⟩

/-- Target statement `erdos_471.variants.ulam_seed` proved from bare bounded even Goldbach on `(21000, 4 * 10 ^ 18)` and ternary prime representations above `4 * 10 ^ 18`. -/
theorem erdos_471_ulam_seed_conditional_thm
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
  intro B
  obtain ⟨S, M, hcard, hS⟩ := exists_finset_large_primes (B + 1)
  refine ⟨M, ?_⟩
  have hsub : S ⊆ stage {3, 5, 7, 11} M := by
    intro p hpS
    obtain ⟨hp, h17, hpM⟩ := hS p hpS
    have hmem := all_eligible_primes_conditional h_goldbach h_ternary p hp
      (by omega) (by omega) (by omega)
    exact mem_stage_mono hpM hmem
  have hle := Finset.card_le_card hsub
  omega

end Erdos471

end
