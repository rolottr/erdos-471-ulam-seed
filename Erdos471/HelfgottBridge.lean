module

public import Erdos471.UlamSeed

/-!
# From prime counts and primes in progressions to Ulam's seed

The finite counting and congruence arguments below use no analytic results.
The last theorem separates the external inputs into four explicit parameters.
-/

@[expose] public section

namespace Erdos471

/-- Ordered triples of odd primes summing to `N`, with repetitions allowed. -/
def oddPrimeTriples (N : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.range N ×ˢ (Finset.range N ×ˢ Finset.range N)).filter fun t =>
    Nat.Prime t.1 ∧ t.1 ≠ 2 ∧
    Nat.Prime t.2.1 ∧ t.2.1 ≠ 2 ∧
    Nat.Prime t.2.2 ∧ t.2.2 ≠ 2 ∧
    t.1 + t.2.1 + t.2.2 = N

/-- At most `9 * N` triples have a repeated entry or an entry in `{13, 17}`. -/
theorem distinct_outside_2_13_17_of_odd_triple_count_thm (N : ℕ)
    (hcard : 9 * N < (oddPrimeTriples N).card) :
    ∃ a b c : ℕ, Nat.Prime a ∧ Nat.Prime b ∧ Nat.Prime c ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      a ≠ 2 ∧ a ≠ 13 ∧ a ≠ 17 ∧
      b ≠ 2 ∧ b ≠ 13 ∧ b ≠ 17 ∧
      c ≠ 2 ∧ c ≠ 13 ∧ c ≠ 17 ∧
      a + b + c = N := by
  -- In each bad case one coordinate determines the triple. The image may
  -- overcount, since we need no primality or positivity test on the codes.
  let decode : ℕ × ℕ → ℕ × ℕ × ℕ
    | (0, x) => (x, x, N - x - x)
    | (1, x) => (x, N - x - x, x)
    | (2, x) => (N - x - x, x, x)
    | (3, x) => (13, x, N - 13 - x)
    | (4, x) => (17, x, N - 17 - x)
    | (5, x) => (x, 13, N - x - 13)
    | (6, x) => (x, 17, N - x - 17)
    | (7, x) => (x, N - x - 13, 13)
    | (_, x) => (x, N - x - 17, 17)
  let codes := Finset.range 9 ×ˢ Finset.range N
  have bound : (codes.image decode).card ≤ 9 * N := by
    exact Finset.card_image_le.trans (by simp [codes])
  obtain ⟨⟨a, b, c⟩, hmem, hout⟩ :=
    Finset.exists_mem_notMem_of_card_lt_card (lt_of_le_of_lt bound hcard)
  simp only [oddPrimeTriples, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hmem
  obtain ⟨⟨ha, hb, _⟩, pa, ha2, pb, hb2, pc, hc2, hsum⟩ := hmem
  have avoid (i x : ℕ) (hi : i < 9) (hx : x < N) : decode (i, x) ≠ (a, b, c) := by
    intro heq
    exact hout (Finset.mem_image.mpr ⟨(i, x), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr hi, Finset.mem_range.mpr hx⟩, heq⟩)
  refine ⟨a, b, c, pa, pb, pc, ?_, ?_, ?_, ha2, ?_, ?_, hb2, ?_, ?_, hc2, ?_, ?_, hsum⟩
  · exact fun h => avoid 0 a (by decide) ha (by simp [decode, h]; omega)
  · exact fun h => avoid 1 a (by decide) ha (by simp [decode, h]; omega)
  · exact fun h => avoid 2 b (by decide) hb (by simp [decode, h]; omega)
  · exact fun h => avoid 3 b (by decide) hb (by simp [decode, h]; omega)
  · exact fun h => avoid 4 b (by decide) hb (by simp [decode, h]; omega)
  · exact fun h => avoid 5 a (by decide) ha (by simp [decode, h]; omega)
  · exact fun h => avoid 6 a (by decide) ha (by simp [decode, h]; omega)
  · exact fun h => avoid 7 a (by decide) ha (by simp [decode, h]; omega)
  · exact fun h => avoid 8 a (by decide) ha (by simp [decode, h]; omega)

/-- Above the cutoff, a prime in the indicated progression leaves a small
even multiple of 221. Any Goldbach pair for that difference works. -/
theorem crt_high_step_mod_221_thm {D N : ℕ}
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
  obtain ⟨a, pa, hlo, hhi, hmod⟩ := h_ap
  obtain ⟨hD, hhalf⟩ := max_lt_iff.mp hlo
  let d := N - a
  have hd : 34 < d := by omega
  have h2 : d % 2 = 0 := by
    have hNodd := hN_prime.eq_two_or_odd.resolve_left (by omega)
    have haodd := pa.eq_two_or_odd.resolve_left (by omega)
    omega
  have h13 : d % 13 = 0 := by omega
  have h17 : d % 17 = 0 := by omega
  obtain ⟨r, s, pr, ps, hrs⟩ := h_goldbach d hd (by omega) (Nat.even_iff.mpr h2)
  have hsr : s + r = d := (Nat.add_comm s r).trans hrs
  exact ⟨a, r, s, pa, pr, ps, by omega, by omega, ne_of_double_mod13 pr hrs h13 (by omega),
    by omega, by omega, by omega,
    ne_of_add_mod_zero ps 2 (by decide) hrs h2 (by omega),
    ne_of_add_mod_zero ps 13 (by decide) hrs h13 (by omega),
    ne_of_add_mod_zero ps 17 (by decide) hrs h17 hd,
    ne_of_add_mod_zero pr 2 (by decide) hsr h2 (by omega),
    ne_of_add_mod_zero pr 13 (by decide) hsr h13 (by omega),
    ne_of_add_mod_zero pr 17 (by decide) hsr h17 hd, by omega⟩

/-- Conditional closure with a direct representation hypothesis only on
the open interval between the progression and counting ranges. -/
theorem erdos_471_ulam_seed_from_published_interfaces_thm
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
  apply erdos_471_ulam_seed_conditional_thm
  · intro d hd
    exact h_goldbach d (lt_trans (by decide) hd)
  intro N hN pN
  rcases le_or_gt N (415 * 10 ^ 18) with hlow | hmid
  · exact crt_high_step_mod_221_thm h_goldbach pN hN (by decide) (h_ap_221 N hN hlow pN)
  rcases lt_or_ge N (10 ^ 27) with hlt | hhigh
  · exact h_mid_window N hmid hlt pN
  exact distinct_outside_2_13_17_of_odd_triple_count_thm N
    (h_helfgott_count N hhigh (pN.odd_of_ne_two (by omega)))

end Erdos471

end
