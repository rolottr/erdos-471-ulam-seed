module

public import Erdos471.UnitClasses663

/-!
# Algebraic CRT Reduction via Bare Bounded Even Goldbach

Proves that for any cutoff `D : ℕ`, if every even integer `d` with `21000 < d < D` is a sum of two
primes (without assuming distinctness or prime exclusions), then every prime `p ≤ D` outside
`{2, 13, 17}` lies in both `stage {3, 5, 7, 11} p` and `stage {3, 5, 7, 11} D`.

For `40000 < p ≤ D`, choosing `a ∈ (3, 19000]` prime with `a ≡ 443 * p (mod 663)` ensures that
`d = p - a` satisfies `21000 < d < D`, `442 ∣ d`, `3 ∣ (p - 2 * a)`, and `p - 2 * a > 2000`,
which forces any two-prime sum `d = r + s` to satisfy all five exclusion conditions
(`r, s ≠ 2`, `r, s ≠ 13`, `r, s ≠ 17`, `r ≠ s`, and `r, s ≠ a`).
-/

@[expose] public section

namespace Erdos471

/-- Any prime divisor of `663 = 3 * 13 * 17` is `3`, `13`, or `17`. -/
theorem prime_dvd_663 {q : ℕ} (hq : Nat.Prime q) (hd : q ∣ 663) :
    q = 3 ∨ q = 13 ∨ q = 17 := by
  have h1 : q ∣ 3 * (13 * 17) := hd
  rcases hq.dvd_mul.mp h1 with h3 | h221
  · left
    exact (Nat.dvd_prime_two_le (by decide : Nat.Prime 3) hq.two_le).mp h3
  · right
    rcases hq.dvd_mul.mp h221 with h13 | h17
    · left
      exact (Nat.dvd_prime_two_le (by decide : Nat.Prime 13) hq.two_le).mp h13
    · right
      exact (Nat.dvd_prime_two_le (by decide : Nat.Prime 17) hq.two_le).mp h17

/-- For every prime `p > 40000`, `(443 * p) % 663` is coprime to `663`. -/
theorem coprime_mul_443_mod_663 {p : ℕ} (hp : Nat.Prime p) (hgt : 40000 < p) :
    Nat.Coprime ((443 * p) % 663) 663 := by
  apply Nat.coprime_of_dvd'
  intro q hq hq1 hq2
  exfalso
  have hqmod : ((443 * p) % 663) % q = 0 := Nat.mod_eq_zero_of_dvd hq1
  rcases prime_dvd_663 hq hq2 with rfl | rfl | rfl
  · have hp3 : 3 ∣ p := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    have hpeq := (Nat.dvd_prime_two_le hp (by decide : 2 ≤ 3)).mp hp3
    omega
  · have hp13 : 13 ∣ p := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    have hpeq := (Nat.dvd_prime_two_le hp (by decide : 2 ≤ 13)).mp hp13
    omega
  · have hp17 : 17 ∣ p := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    have hpeq := (Nat.dvd_prime_two_le hp (by decide : 2 ≤ 17)).mp hp17
    omega

/-- Helper: a prime `q` cannot have `q % m = 0` for any `2 ≤ m < q`. -/
theorem not_prime_of_mod_zero {q : ℕ} (hq : Nat.Prime q) (m : ℕ) (hm2 : 2 ≤ m) (hmlt : m < q)
    (hqm : q % m = 0) : False := by
  have heq := (Nat.dvd_prime_two_le hq hm2).mp (Nat.dvd_iff_mod_eq_zero.mpr hqm)
  omega

/-- Congruence consequences of `a % 663 = (443 * p) % 663` for odd `p > 40000` and odd `a ≤ 19000`. -/
theorem crt_mod_facts {p a : ℕ} (_hp : 40000 < p) (_ha : a ≤ 19000)
    (hp_odd : p % 2 = 1) (ha_odd : a % 2 = 1)
    (hmod : a % 663 = (443 * p) % 663) :
    (p - a) % 2 = 0 ∧ (p - a) % 13 = 0 ∧ (p - a) % 17 = 0 ∧ (p - 2 * a) % 3 = 0 := by
  have h2 : (p - a) % 2 = 0 := by omega
  have hq : a + 663 * ((443 * p) / 663) = 443 * p + 663 * (a / 663) := by omega
  clear hmod hp_odd ha_odd
  refine ⟨h2, ?_, ?_, ?_⟩
  · omega
  · omega
  · omega

/-- Exclusion helper for Cases 1–3: if `r + s = d`, `m ∣ d`, `2 * m < d`, and `s` is prime, then `r ≠ m`. -/
theorem ne_of_add_mod_zero {r s d : ℕ} (hs : Nat.Prime s) (m : ℕ) (hm2 : 2 ≤ m)
    (hsum : r + s = d) (hd : d % m = 0) (hgt : 2 * m < d) : r ≠ m := by
  intro hr
  subst hr
  have hms : s % r = 0 := by
    rw [← Nat.add_mod_left r s, hsum, hd]
  exact not_prime_of_mod_zero hs r hm2 (by omega) hms

/-- Exclusion helper for Case 4: if `r + s = d`, `13 ∣ d`, `26 < d`, and `r` is prime, then `r ≠ s`. -/
theorem ne_of_double_mod13 {r s d : ℕ} (hr : Nat.Prime r)
    (hsum : r + s = d) (hd13 : d % 13 = 0) (hgt : 26 < d) : r ≠ s := by
  intro heq
  exact not_prime_of_mod_zero hr 13 (by decide) (by omega) (by omega)

/-- Exclusion helper for Case 5: if `r + s = p - a`, `3 ∣ p - 2 * a`, `3 < p - 2 * a`, and `s` is prime, then `a ≠ r`. -/
theorem ne_of_sub_two_mod3 {p a r s : ℕ} (hs : Nat.Prime s)
    (hsum : r + s = p - a) (h3 : (p - 2 * a) % 3 = 0) (hgt : 3 < p - 2 * a) : a ≠ r := by
  intro heq
  exact not_prime_of_mod_zero hs 3 (by decide) (by omega) (by omega)

/-- Single CRT + bare even Goldbach step for a prime `40000 < p ≤ D`. -/
theorem crt_goldbach_step {D p : ℕ}
    (h_goldbach : ∀ d : ℕ, 21000 < d → d < D → Even d →
      ∃ r s : ℕ, Nat.Prime r ∧ Nat.Prime s ∧ r + s = d)
    (hp : Nat.Prime p) (hgt : 40000 < p) (hle : p ≤ D) :
    ∃ a r s : ℕ,
      Nat.Prime a ∧ Nat.Prime r ∧ Nat.Prime s ∧
      a ≠ r ∧ a ≠ s ∧ r ≠ s ∧
      a ≠ 2 ∧ a ≠ 13 ∧ a ≠ 17 ∧
      r ≠ 2 ∧ r ≠ 13 ∧ r ≠ 17 ∧
      s ≠ 2 ∧ s ≠ 13 ∧ s ≠ 17 ∧
      a < p ∧ r < p ∧ s < p ∧ a + r + s = p := by
  have hcop : Nat.Coprime ((443 * p) % 663) 663 := coprime_mul_443_mod_663 hp hgt
  obtain ⟨a, ha3, ha19000, ha_prime, ha_mod, _⟩ :=
    unit_classes_663_thm ((443 * p) % 663) (Nat.mod_lt _ (by decide)) hcop
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have ha_odd : a % 2 = 1 := ha_prime.eq_two_or_odd.resolve_left (by omega)
  have ha2 : a ≠ 2 := by omega
  have ha13 : a ≠ 13 := by
    intro h
    rw [h] at ha_mod
    have hgcd : Nat.gcd ((443 * p) % 663) 663 = 1 := Nat.coprime_iff_gcd_eq_one.mp hcop
    rw [← ha_mod] at hgcd
    exact absurd hgcd (by decide)
  have ha17 : a ≠ 17 := by
    intro h
    rw [h] at ha_mod
    have hgcd : Nat.gcd ((443 * p) % 663) 663 = 1 := Nat.coprime_iff_gcd_eq_one.mp hcop
    rw [← ha_mod] at hgcd
    exact absurd hgcd (by decide)
  obtain ⟨hd_mod2, hd_mod13, hd_mod17, h2a_mod3⟩ :=
    crt_mod_facts hgt ha19000 hp_odd ha_odd ha_mod
  clear ha_mod hp_odd ha_odd hcop
  let d := p - a
  have hd_lo : 21000 < d := by omega
  have hd_hi : d < D := by omega
  have hd_even : Even d := Nat.even_iff.mpr hd_mod2
  obtain ⟨r, s, hr_prime, hs_prime, hrs⟩ := h_goldbach d hd_lo hd_hi hd_even
  have hrs_comm : s + r = d := Nat.add_comm r s ▸ hrs
  have hr2 : r ≠ 2 := ne_of_add_mod_zero hs_prime 2 (by decide) hrs hd_mod2 (by omega)
  have hs2 : s ≠ 2 := ne_of_add_mod_zero hr_prime 2 (by decide) hrs_comm hd_mod2 (by omega)
  have hr13 : r ≠ 13 := ne_of_add_mod_zero hs_prime 13 (by decide) hrs hd_mod13 (by omega)
  have hs13 : s ≠ 13 := ne_of_add_mod_zero hr_prime 13 (by decide) hrs_comm hd_mod13 (by omega)
  have hr17 : r ≠ 17 := ne_of_add_mod_zero hs_prime 17 (by decide) hrs hd_mod17 (by omega)
  have hs17 : s ≠ 17 := ne_of_add_mod_zero hr_prime 17 (by decide) hrs_comm hd_mod17 (by omega)
  have hrs_ne : r ≠ s := ne_of_double_mod13 hr_prime hrs hd_mod13 (by omega)
  have har_ne : a ≠ r := ne_of_sub_two_mod3 hs_prime hrs h2a_mod3 (by omega)
  have has_ne : a ≠ s := ne_of_sub_two_mod3 hr_prime hrs_comm h2a_mod3 (by omega)
  clear hd_mod2 hd_mod13 hd_mod17 h2a_mod3
  exact ⟨a, r, s, ha_prime, hr_prime, hs_prime,
    har_ne, has_ne, hrs_ne,
    ha2, ha13, ha17,
    hr2, hr13, hr17,
    hs2, hs13, hs17,
    by omega, by omega, by omega, by omega⟩

/-- Coverage through any cutoff `D` conditional solely on bare bounded even Goldbach on `(21000, D)`. -/
theorem crt_goldbach_reduction_thm (D : ℕ)
    (h_goldbach : ∀ d : ℕ, 21000 < d → d < D → Even d →
      ∃ r s : ℕ, Nat.Prime r ∧ Nat.Prime s ∧ r + s = d) :
    ∀ p : ℕ, p ≤ D → Nat.Prime p → p ≠ 2 → p ≠ 13 → p ≠ 17 →
      p ∈ stage {3, 5, 7, 11} p ∧ p ∈ stage {3, 5, 7, 11} D := by
  intro p
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    intro hpD hp h2 h13 h17
    rcases le_or_gt p 40000 with hle | hgt
    · have hp_self := (base_40000_complete_thm p hle hp h2 h13 h17).1
      exact ⟨hp_self, mem_stage_mono hpD hp_self⟩
    · obtain ⟨a, r, s, ha_p, hr_p, hs_p, har, has, hrs,
        ha2, ha13, ha17, hr2, hr13, hr17, hs2, hs13, hs17,
        hap, hrp, hsp, hsum⟩ := crt_goldbach_step h_goldbach hp hgt hpD
      have ha_self := (ih a hap (by omega) ha_p ha2 ha13 ha17).1
      have hr_self := (ih r hrp (by omega) hr_p hr2 hr13 hr17).1
      have hs_self := (ih s hsp (by omega) hs_p hs2 hs13 hs17).1
      have ha_pm1 : a ∈ stage {3, 5, 7, 11} (p - 1) := mem_stage_mono (by omega) ha_self
      have hr_pm1 : r ∈ stage {3, 5, 7, 11} (p - 1) := mem_stage_mono (by omega) hr_self
      have hs_pm1 : s ∈ stage {3, 5, 7, 11} (p - 1) := mem_stage_mono (by omega) hs_self
      have hp_self : p ∈ stage {3, 5, 7, 11} p := by
        have h1 := mem_stage_of_distinct_prime_sum_thm {3, 5, 7, 11} (p - 1) a r s p
          ha_pm1 hr_pm1 hs_pm1 har has hrs hp hsum.symm
        have heq : p - 1 + 1 = p := by omega
        rw [heq] at h1
        exact h1
      exact ⟨hp_self, mem_stage_mono hpD hp_self⟩

end Erdos471

end
