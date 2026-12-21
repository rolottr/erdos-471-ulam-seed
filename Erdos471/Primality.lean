module

public import Mathlib.Data.Nat.Prime.Basic

/-!
# Computable Primality Checker for Small Natural Numbers

Defines a fuel-bounded trial-division primality checker `isPrimeSmall` valid for all `n ≤ 40000`
(testing odd divisors `3, 5, ..., 201`, since `203^2 = 41209 > 40000`), together with both
soundness (`isPrimeSmall_sound`) and completeness (`isPrimeSmall_complete`) proofs.
-/

@[expose] public section

namespace Erdos471

/-- Check that `n` has no odd divisor `k ≥ d` with `k * k ≤ n`, stepping by `2` for `fuel` steps. -/
def noOddDiv (n d : ℕ) : ℕ → Bool
  | 0 => decide (n < d * d)
  | fuel + 1 =>
    if n < d * d then true
    else if n % d == 0 then false
    else noOddDiv n (d + 2) fuel

/-- Computable primality test covering all `n ≤ 40000` (`203^2 = 41209 > 40000`). -/
def isPrimeSmall (n : ℕ) : Bool :=
  (n == 2) || (decide (3 ≤ n) && (n % 2 == 1) && noOddDiv n 3 100)

/-- If `noOddDiv n d fuel = true` for odd `d`, then no odd `k ≥ d` with `k * k ≤ n` divides `n`. -/
theorem noOddDiv_sound (n : ℕ) :
    ∀ (fuel d : ℕ), d % 2 = 1 → noOddDiv n d fuel = true →
      ∀ k : ℕ, d ≤ k → k % 2 = 1 → k * k ≤ n → ¬ (k ∣ n) := by
  intro fuel
  induction fuel with
  | zero =>
    intro d _ h k hdk _ hkn _
    simp only [noOddDiv, decide_eq_true_eq] at h
    have hmul : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
    omega
  | succ fuel ih =>
    intro d hd h k hdk hkodd hkn hkdvd
    by_cases hlt : n < d * d
    · have hmul : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega
    · simp only [noOddDiv, hlt, ↓reduceIte] at h
      by_cases hmod : n % d = 0
      · simp only [hmod, beq_self_eq_true, ↓reduceIte] at h
        exact Bool.noConfusion h
      · have hbeq : (n % d == 0) = false := beq_false_of_ne hmod
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hkeq : k = d
        · subst hkeq
          exact hmod (Nat.mod_eq_zero_of_dvd hkdvd)
        · exact ih (d + 2) (by omega) h k (by omega) hkodd hkn hkdvd

/-- Soundness of `isPrimeSmall`: whenever `isPrimeSmall n = true`, `n` is prime. -/
theorem isPrimeSmall_sound (n : ℕ) (h : isPrimeSmall n = true) : Nat.Prime n := by
  simp only [isPrimeSmall, Bool.or_eq_true, Bool.and_eq_true, and_assoc, beq_iff_eq,
    decide_eq_true_eq] at h
  rcases h with rfl | ⟨hge3, hodd, hnodiv⟩
  · exact Nat.prime_two
  · by_contra hnp
    have hpos : 0 < n := by omega
    have hne1 : n ≠ 1 := by omega
    have hmp : Nat.Prime n.minFac := Nat.minFac_prime hne1
    have hmdvd : n.minFac ∣ n := Nat.minFac_dvd n
    have hmsq : n.minFac * n.minFac ≤ n := by
      have hsq := Nat.minFac_sq_le_self hpos hnp
      rw [Nat.pow_two] at hsq
      exact hsq
    have hmne2 : n.minFac ≠ 2 := by
      intro hm2
      rw [hm2] at hmdvd
      have hmod2 : n % 2 = 0 := Nat.mod_eq_zero_of_dvd hmdvd
      omega
    have hmodd : n.minFac % 2 = 1 := hmp.eq_two_or_odd.resolve_left hmne2
    have hmge3 : 3 ≤ n.minFac := by
      have h2 := hmp.two_le
      omega
    exact noOddDiv_sound n 100 3 (by decide) hnodiv n.minFac hmge3 hmodd hmsq hmdvd

/-- Completeness of `noOddDiv` for primes within the fuel square bound. -/
theorem noOddDiv_complete {n : ℕ} (hp : Nat.Prime n) :
    ∀ (fuel d : ℕ), 2 ≤ d → n < (d + 2 * fuel) * (d + 2 * fuel) → noOddDiv n d fuel = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro d _ hlt
    simp only [noOddDiv, decide_eq_true_eq]
    simpa only [Nat.mul_zero, Nat.add_zero] using hlt
  | succ fuel ih =>
    intro d hd hlt
    simp only [noOddDiv]
    by_cases h1 : n < d * d
    · simp only [h1, ↓reduceIte]
    · simp only [h1, ↓reduceIte]
      have hdn : d < n := by
        have h2 : 2 * d ≤ d * d := Nat.mul_le_mul_right d hd
        omega
      have hndvd : ¬ (d ∣ n) := by
        intro hdvd
        have heq := (Nat.dvd_prime_two_le hp hd).mp hdvd
        omega
      have hmod : n % d ≠ 0 := fun h0 => hndvd (Nat.dvd_iff_mod_eq_zero.mpr h0)
      have hbeq : (n % d == 0) = false := beq_false_of_ne hmod
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      apply ih (d + 2) (by omega)
      have heq : d + 2 + 2 * fuel = d + 2 * (fuel + 1) := by omega
      rw [heq]
      exact hlt

/-- Completeness of `isPrimeSmall` for all primes `n ≤ 40000`. -/
theorem isPrimeSmall_complete {n : ℕ} (hp : Nat.Prime n) (hle : n ≤ 40000) :
    isPrimeSmall n = true := by
  simp only [isPrimeSmall, Bool.or_eq_true, Bool.and_eq_true, and_assoc, beq_iff_eq,
    decide_eq_true_eq]
  rcases hp.eq_two_or_odd with rfl | hodd
  · left
    rfl
  · right
    have hge3 : 3 ≤ n := by
      have h2 := hp.two_le
      omega
    exact ⟨hge3, hodd, noOddDiv_complete hp 100 3 (by decide) (by omega)⟩

end Erdos471

end
