module

public import Erdos471.HelfgottBridge

/-!
# A 28-class prime ladder for Ulam's seed

If `N ≡ 1` modulo 3, choose a rung congruent to 2 modulo 3 and to `N` modulo 13.
If `N ≡ 2` modulo 3, choose a rung congruent to 1 modulo 3 and to `N` modulo 17.
The Chinese remainder theorem gives 12 classes modulo 39 and 16 modulo 51.
The ladder hypothesis asserts only the existence of primes in the required windows.
-/

@[expose] public section

namespace Erdos471

/-- Only the smaller Goldbach summand can be forbidden. If it equals 13 or 17,
the congruences give a proper divisor of the other prime. -/
private theorem proth_rung_step {N a : ℕ}
    (h_goldbach_min : ∀ d : ℕ, 20000 ≤ d → d ≤ 4 * 10 ^ 18 → Even d →
      ∃ r s : ℕ, Nat.Prime r ∧ Nat.Prime s ∧ r ≤ 9781 ∧ r + s = d)
    (hN_prime : Nat.Prime N) (hN_gt : 415 * 10 ^ 18 < N)
    (ha_prime : Nat.Prime a) (ha_lo : 20000 < N - a) (ha_hi : N - a ≤ 4 * 10 ^ 18)
    (h13 : (N - a) % 13 = 0 ∨ (N - a) % 3 = 1)
    (h17 : (N - a) % 17 = 0 ∨ (N - a) % 3 = 2) :
    ∃ p r s : ℕ, Nat.Prime p ∧ Nat.Prime r ∧ Nat.Prime s ∧
      p ≠ r ∧ p ≠ s ∧ r ≠ s ∧
      p ≠ 2 ∧ p ≠ 13 ∧ p ≠ 17 ∧
      r ≠ 2 ∧ r ≠ 13 ∧ r ≠ 17 ∧
      s ≠ 2 ∧ s ≠ 13 ∧ s ≠ 17 ∧
      p + r + s = N := by
  have h2 : (N - a) % 2 = 0 := by
    have hNodd := hN_prime.eq_two_or_odd.resolve_left (by omega)
    have haodd := ha_prime.eq_two_or_odd.resolve_left (by omega)
    omega
  obtain ⟨r, s, pr, ps, hr, hrs⟩ :=
    h_goldbach_min (N - a) ha_lo.le ha_hi (Nat.even_iff.mpr h2)
  have hr13 : r ≠ 13 := by
    rcases h13 with h | h
    · exact ne_of_add_mod_zero ps 13 (by decide) hrs h (by omega)
    · intro heq
      exact not_prime_of_mod_zero ps 3 (by decide) (by omega) (by omega)
  have hr17 : r ≠ 17 := by
    rcases h17 with h | h
    · exact ne_of_add_mod_zero ps 17 (by decide) hrs h (by omega)
    · intro heq
      exact not_prime_of_mod_zero ps 3 (by decide) (by omega) (by omega)
  clear h13 h17
  exact ⟨a, r, s, ha_prime, pr, ps, by omega, by omega, by omega,
    by omega, by omega, by omega,
    ne_of_add_mod_zero ps 2 (by decide) hrs h2 (by omega), hr13, hr17,
    by omega, by omega, by omega, by omega⟩

/-- A rung modulo 39 makes the two forbidden complements divisible by 13 and 3. -/
theorem proth_rung_step_mod_39_thm {N a : ℕ}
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
  exact proth_rung_step h_goldbach_min hN_prime hN_gt ha_prime ha_lo ha_hi
    (.inl (by omega)) (.inr (by omega))

/-- A rung modulo 51 makes the two forbidden complements divisible by 3 and 17. -/
theorem proth_rung_step_mod_51_thm {N a : ℕ}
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
  exact proth_rung_step h_goldbach_min hN_prime hN_gt ha_prime ha_lo ha_hi
    (.inr (by omega)) (.inl (by omega))

/-- The two families of ladder classes suffice for the entire middle interval.
Below 20000 the progression argument needs only bare Goldbach. -/
theorem erdos_471_ulam_seed_from_proth_ladder_28_thm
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
  refine erdos_471_ulam_seed_from_published_interfaces_thm ?_ h_ap_221 ?_ h_helfgott_count
  · intro d hlo hhi heven
    obtain ⟨r, s, pr, ps, _, hrs⟩ := h_goldbach_min d hlo hhi.le heven
    exact ⟨r, s, pr, ps, hrs⟩
  intro N hlo hhi pN
  have hmin : ∀ d : ℕ, 20000 ≤ d → d ≤ 4 * 10 ^ 18 → Even d →
      ∃ r s : ℕ, Nat.Prime r ∧ Nat.Prime s ∧ r ≤ 9781 ∧ r + s = d := by
    intro d hd hu he
    obtain ⟨r, s, pr, ps, hr, hrs⟩ := h_goldbach_min d (by omega) hu he
    exact ⟨r, s, pr, ps, hr hd, hrs⟩
  obtain ⟨ladder39, ladder51⟩ := h_proth_ladder N hlo hhi
  have h3 : N % 3 ≠ 0 := not_prime_of_mod_zero pN 3 (by decide) (by omega)
  rcases show N % 3 = 1 ∨ N % 3 = 2 by omega with h | h
  · have h13 : N % 13 ≠ 0 := not_prime_of_mod_zero pN 13 (by decide) (by omega)
    obtain ⟨a, pa, hl, hu, ha3, ha13⟩ := ladder39 (N % 13) (by omega) (by omega)
    exact proth_rung_step_mod_39_thm hmin pN hlo pa hl hu h ha3 ha13
  · have h17 : N % 17 ≠ 0 := not_prime_of_mod_zero pN 17 (by decide) (by omega)
    obtain ⟨a, pa, hl, hu, ha3, ha17⟩ := ladder51 (N % 17) (by omega) (by omega)
    exact proth_rung_step_mod_51_thm hmin pN hlo pa hl hu h ha3 ha17

end Erdos471

end
