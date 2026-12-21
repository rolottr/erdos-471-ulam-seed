module

public import Mathlib.Data.Finset.Lattice.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Nat.Prime.Basic

/-!
# Core Definitions and Elementary Properties for Erdős Problem #471

Replicates the exact `Erdos471.step` and `Erdos471.stage` definitions from
`FormalConjectures/ErdosProblems/471.lean` (`google-deepmind/formal-conjectures`,
commit `e688457d92e4b8e29c5b1d9929df72c01d00191a`) using Mathlib primitives only,
and proves the foundational structural properties for Ulam's seed `{3, 5, 7, 11}`.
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

/-- Every stage step retains all existing members of `Q`. -/
theorem subset_step (Q : Finset ℕ) : Q ⊆ step Q :=
  Finset.subset_union_left

/-- The first stage for Ulam's seed `{3, 5, 7, 11}` adjoins exactly `19` and `23`. -/
theorem stage_one_exact_thm :
    stage {3, 5, 7, 11} 1 = {3, 5, 7, 11, 19, 23} := by
  decide

/-- The stage sequence `stage Q` is monotone with respect to the stage index. -/
theorem stage_monotone_thm (Q : Finset ℕ) (i j : ℕ) (h : i ≤ j) :
    stage Q i ⊆ stage Q j := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | step _ ih => exact Finset.Subset.trans ih (subset_step _)

/-- Element-level monotonicity for `stage Q`: avoids unifying `Q` across large stage indices. -/
theorem mem_stage_mono {Q : Finset ℕ} {i j x : ℕ} (h : i ≤ j) (hx : x ∈ stage Q i) :
    x ∈ stage Q j :=
  stage_monotone_thm Q i j h hx

/-- A prime equal to the sum of three pairwise distinct members of `stage Q i` lies in `stage Q (i + 1)`. -/
theorem mem_stage_of_distinct_prime_sum_thm (Q : Finset ℕ) (i a b c p : ℕ)
    (ha : a ∈ stage Q i) (hb : b ∈ stage Q i) (hc : c ∈ stage Q i)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hp : Nat.Prime p) (hsum : p = a + b + c) :
    p ∈ stage Q (i + 1) := by
  rw [stage, step, Finset.mem_union]
  right
  rw [Finset.mem_image]
  refine ⟨((a, b), c), ?_, hsum.symm⟩
  rw [Finset.mem_filter]
  refine ⟨?_, hab, hac, hbc, hsum ▸ hp⟩
  simp only [Finset.product_eq_sprod, Finset.mem_product]
  exact ⟨⟨ha, hb⟩, hc⟩

/-- Every element of `stage {3, 5, 7, 11} i` is an odd prime at least `3` and distinct from `13` and `17`. -/
theorem stage_ulam_invariant (i : ℕ) :
    ∀ x ∈ stage {3, 5, 7, 11} i,
      Nat.Prime x ∧ 3 ≤ x ∧ x % 2 = 1 ∧ x ≠ 13 ∧ x ≠ 17 := by
  induction i with
  | zero =>
    intro x hx
    simp only [stage, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide
  | succ i ih =>
    intro x hx
    rw [stage, step, Finset.mem_union] at hx
    rcases hx with hx | hx
    · exact ih x hx
    · rw [Finset.mem_image] at hx
      rcases hx with ⟨⟨⟨a, b⟩, c⟩, hmem, rfl⟩
      rw [Finset.mem_filter] at hmem
      rcases hmem with ⟨hprod, hab, hac, hbc, hp⟩
      simp only [Finset.product_eq_sprod, Finset.mem_product] at hprod
      rcases hprod with ⟨⟨ha, hb⟩, hc⟩
      obtain ⟨hap, ha3, haodd, _, _⟩ := ih a ha
      obtain ⟨hbp, hb3, hbodd, _, _⟩ := ih b hb
      obtain ⟨hcp, hc3, hcodd, _, _⟩ := ih c hc
      have ha9 : a ≠ 9 := fun h => absurd (h ▸ hap) (by decide)
      have hb9 : b ≠ 9 := fun h => absurd (h ▸ hbp) (by decide)
      have hc9 : c ≠ 9 := fun h => absurd (h ▸ hcp) (by decide)
      dsimp only at hab hac hbc hp ⊢
      exact ⟨hp, by omega, by omega, by omega, by omega⟩

/-- The primes `2`, `13`, and `17` never enter any stage starting from Ulam's seed `{3, 5, 7, 11}`. -/
theorem excluded_primes_thm :
    ∀ i : ℕ, 2 ∉ stage {3, 5, 7, 11} i ∧ 13 ∉ stage {3, 5, 7, 11} i ∧ 17 ∉ stage {3, 5, 7, 11} i := by
  intro i
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h2 := (stage_ulam_invariant i 2 h).2.1
    omega
  · exact (stage_ulam_invariant i 13 h).2.2.2.1 rfl
  · exact (stage_ulam_invariant i 17 h).2.2.2.2 rfl

end Erdos471

end
