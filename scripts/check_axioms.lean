module

public import Solution

/-!
# Kernel Type-Check and Axiom Report for `Solution`

Verifies via kernel-checked `private example` declarations that all fourteen public theorems in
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

private example (N : ℕ)
    (hcard : 9 * N < (Erdos471.oddPrimeTriples N).card) :
    ∃ a b c : ℕ, Nat.Prime a ∧ Nat.Prime b ∧ Nat.Prime c ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      a ≠ 2 ∧ a ≠ 13 ∧ a ≠ 17 ∧
      b ≠ 2 ∧ b ≠ 13 ∧ b ≠ 17 ∧
      c ≠ 2 ∧ c ≠ 13 ∧ c ≠ 17 ∧
      a + b + c = N :=
  Erdos471.distinct_outside_2_13_17_of_odd_triple_count N hcard

private example {D N : ℕ}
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
  Erdos471.crt_high_step_mod_221 h_goldbach hN_prime hN_gt hD_ge h_ap

private example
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
    (h_helfgott_count : ∀ N : ℕ, 10 ^ 27 ≤ N → Odd N → 9 * N < (Erdos471.oddPrimeTriples N).card) :
    ∀ B : ℕ, ∃ i : ℕ, B < (Erdos471.stage {3, 5, 7, 11} i).card :=
  Erdos471.erdos_471_ulam_seed_from_published_interfaces h_goldbach h_ap_221 h_mid_window h_helfgott_count

private example {N a : ℕ}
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
  Erdos471.proth_rung_step_mod_39 h_goldbach_min hN_prime hN_gt ha_prime ha_lo ha_hi hN3 ha3 ha13

private example {N a : ℕ}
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
  Erdos471.proth_rung_step_mod_51 h_goldbach_min hN_prime hN_gt ha_prime ha_lo ha_hi hN3 ha3 ha17

private example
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
    (h_helfgott_count : ∀ N : ℕ, 10 ^ 27 ≤ N → Odd N → 9 * N < (Erdos471.oddPrimeTriples N).card) :
    ∀ B : ℕ, ∃ i : ℕ, B < (Erdos471.stage {3, 5, 7, 11} i).card :=
  Erdos471.erdos_471_ulam_seed_from_proth_ladder_28 h_goldbach_min h_ap_221 h_proth_ladder h_helfgott_count

#print axioms Erdos471.stage_one_exact
#print axioms Erdos471.excluded_primes
#print axioms Erdos471.stage_monotone
#print axioms Erdos471.mem_stage_of_distinct_prime_sum
#print axioms Erdos471.base_40000_complete
#print axioms Erdos471.unit_classes_663
#print axioms Erdos471.crt_goldbach_reduction
#print axioms Erdos471.erdos_471_ulam_seed_conditional
#print axioms Erdos471.distinct_outside_2_13_17_of_odd_triple_count
#print axioms Erdos471.crt_high_step_mod_221
#print axioms Erdos471.erdos_471_ulam_seed_from_published_interfaces
#print axioms Erdos471.proth_rung_step_mod_39
#print axioms Erdos471.proth_rung_step_mod_51
#print axioms Erdos471.erdos_471_ulam_seed_from_proth_ladder_28

end
