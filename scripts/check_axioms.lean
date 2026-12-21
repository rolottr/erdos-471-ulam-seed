module

public import Solution

/-!
# Kernel Type-Check and Axiom Report for `Solution`

Verifies via kernel-checked `private example` declarations that all eight public theorems in
`Solution` have their exact intended types, and prints the axioms each theorem reaches.
Run with `lake env lean scripts/check_axioms.lean`.
-/

@[expose] public section

private example :
    Erdos471.stage {3, 5, 7, 11} 1 = {3, 5, 7, 11, 19, 23} :=
  Erdos471.stage_one_exact

private example :
    ∀ i : ℕ, 2 ∉ Erdos471.stage {3, 5, 7, 11} i ∧
      13 ∉ Erdos471.stage {3, 5, 7, 11} i ∧
      17 ∉ Erdos471.stage {3, 5, 7, 11} i :=
  Erdos471.excluded_primes

private example :
    ∀ (Q : Finset ℕ) (i j : ℕ), i ≤ j → Erdos471.stage Q i ⊆ Erdos471.stage Q j :=
  Erdos471.stage_monotone

private example :
    ∀ (Q : Finset ℕ) (i a b c p : ℕ),
      a ∈ Erdos471.stage Q i → b ∈ Erdos471.stage Q i → c ∈ Erdos471.stage Q i →
      a ≠ b → a ≠ c → b ≠ c → Nat.Prime p → p = a + b + c →
      p ∈ Erdos471.stage Q (i + 1) :=
  Erdos471.mem_stage_of_distinct_prime_sum

private example :
    ∀ p : ℕ, p ≤ 40000 → Nat.Prime p → p ≠ 2 → p ≠ 13 → p ≠ 17 →
      p ∈ Erdos471.stage {3, 5, 7, 11} p ∧ p ∈ Erdos471.stage {3, 5, 7, 11} 40000 :=
  Erdos471.base_40000_complete

private example :
    ∀ r : ℕ, r < 663 → Nat.Coprime r 663 →
      ∃ a : ℕ, 3 < a ∧ a ≤ 19000 ∧ Nat.Prime a ∧ a % 663 = r ∧
        a ∈ Erdos471.stage {3, 5, 7, 11} a :=
  Erdos471.unit_classes_663

private example :
    ∀ (D : ℕ),
      (∀ d : ℕ, 21000 < d → d < D → Even d →
        ∃ r s : ℕ, Nat.Prime r ∧ Nat.Prime s ∧ r + s = d) →
      ∀ p : ℕ, p ≤ D → Nat.Prime p → p ≠ 2 → p ≠ 13 → p ≠ 17 →
        p ∈ Erdos471.stage {3, 5, 7, 11} p ∧ p ∈ Erdos471.stage {3, 5, 7, 11} D :=
  Erdos471.crt_goldbach_reduction

private example :
    (∀ d : ℕ, 21000 < d → d < 4 * 10 ^ 18 → Even d →
      ∃ r s : ℕ, Nat.Prime r ∧ Nat.Prime s ∧ r + s = d) →
    (∀ N : ℕ, 4 * 10 ^ 18 < N → Nat.Prime N →
      ∃ a b c : ℕ, Nat.Prime a ∧ Nat.Prime b ∧ Nat.Prime c ∧
        a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        a ≠ 2 ∧ a ≠ 13 ∧ a ≠ 17 ∧
        b ≠ 2 ∧ b ≠ 13 ∧ b ≠ 17 ∧
        c ≠ 2 ∧ c ≠ 13 ∧ c ≠ 17 ∧
        a + b + c = N) →
    ∀ B : ℕ, ∃ i : ℕ, B < (Erdos471.stage {3, 5, 7, 11} i).card :=
  Erdos471.erdos_471_ulam_seed_conditional

#print axioms Erdos471.stage_one_exact
#print axioms Erdos471.excluded_primes
#print axioms Erdos471.stage_monotone
#print axioms Erdos471.mem_stage_of_distinct_prime_sum
#print axioms Erdos471.base_40000_complete
#print axioms Erdos471.unit_classes_663
#print axioms Erdos471.crt_goldbach_reduction
#print axioms Erdos471.erdos_471_ulam_seed_conditional

end
