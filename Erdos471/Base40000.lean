module

public import Erdos471.Defs
public import Erdos471.Primality

/-!
# Unconditional Base Coverage through `40000`

Generated deterministically by `scripts/gen_tables.py`. Proves unconditionally in Lean 4 that
every prime `p ≤ 40000` outside `{2, 13, 17}` lies in both `stage {3, 5, 7, 11} p` and
`stage {3, 5, 7, 11} 40000`.

The certificate avoids enumerating all 4,196 non-seed primes by using a three-layer structure:
1. All 69 non-seed usable primes `p ≤ 383` are verified directly by distinct-triple witnesses from
   `{3, 5, 7, 11}` (`smallTable`).
2. Every even integer `e ∈ [22, 672]` is exhibited as `a + b` with `a < b ≤ 359` in `smallMembers`
   (`evenPairChunks`, 326 pairs split into shallow chunks of at most 40 entries).
3. A 61-step prime ladder from `367` to `39581` with gaps in `[22, 650]` (`ladderTail`) climbs via
   `evenPairChunks` into `stage {3, 5, 7, 11} 130` and covers every prime `p ∈ [389, 40000]` in
   one additional step into `stage {3, 5, 7, 11} 131`.
-/

@[expose] public section

namespace Erdos471

/-- Computable list membership on `ℕ`. -/
def memNat (x : ℕ) : List ℕ → Bool
  | [] => false
  | y :: ys => (x == y) || memNat x ys

/-- Soundness of `memNat`. -/
theorem memNat_sound {x : ℕ} : ∀ {ls : List ℕ}, memNat x ls = true → x ∈ ls
  | [], h => Bool.noConfusion h
  | y :: ys, h => by
    simp only [memNat, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | h'
    · exact List.mem_cons.mpr (Or.inl rfl)
    · exact List.mem_cons.mpr (Or.inr (memNat_sound h'))

/-- Initial Ulam seed as a list. -/
def seedList : List ℕ := [3, 5, 7, 11]

/-- Ordered distinct-triple witness chain for all 69 non-seed usable primes `p ≤ 383`. -/
def smallTable : List (ℕ × ℕ × ℕ × ℕ) := [
  (19, 3, 5, 11), (23, 5, 7, 11), (29, 3, 7, 19), (31, 3, 5, 23),
  (37, 3, 5, 29), (41, 3, 7, 31), (43, 3, 11, 29), (47, 3, 7, 37),
  (53, 3, 7, 43), (59, 3, 19, 37), (61, 3, 5, 53), (67, 3, 5, 59),
  (71, 3, 7, 61), (73, 3, 11, 59), (79, 3, 5, 71), (83, 3, 7, 73),
  (89, 3, 7, 79), (97, 3, 5, 89), (101, 3, 19, 79), (103, 3, 11, 89),
  (107, 3, 7, 97), (109, 3, 5, 101), (113, 3, 7, 103), (127, 3, 11, 113),
  (131, 3, 19, 109), (137, 3, 7, 127), (139, 3, 5, 131), (149, 3, 7, 139),
  (151, 3, 11, 137), (157, 3, 5, 149), (163, 3, 11, 149), (167, 3, 7, 157),
  (173, 3, 7, 163), (179, 3, 19, 157), (181, 3, 5, 173), (191, 3, 7, 181),
  (193, 3, 11, 179), (197, 3, 31, 163), (199, 3, 5, 191), (211, 3, 11, 197),
  (223, 3, 23, 197), (227, 3, 31, 193), (229, 3, 29, 197), (233, 3, 7, 223),
  (239, 3, 7, 229), (241, 3, 5, 233), (251, 3, 7, 241), (257, 3, 31, 223),
  (263, 3, 19, 241), (269, 3, 37, 229), (271, 3, 5, 263), (277, 3, 5, 269),
  (281, 3, 7, 271), (283, 3, 11, 269), (293, 3, 7, 283), (307, 3, 11, 293),
  (311, 3, 31, 277), (313, 3, 29, 281), (317, 3, 7, 307), (331, 3, 11, 317),
  (337, 3, 23, 311), (347, 3, 7, 337), (349, 3, 29, 317), (353, 3, 19, 331),
  (359, 3, 7, 349), (367, 3, 5, 359), (373, 3, 11, 359), (379, 3, 23, 353),
  (383, 3, 7, 373)
]

/-- Collect all members generated along a witness chain starting from `acc`. -/
def chainMembers (acc : List ℕ) : List (ℕ × ℕ × ℕ × ℕ) → List ℕ
  | [] => acc
  | (p, _, _, _) :: rest => chainMembers (p :: acc) rest

/-- All 73 usable primes `p ≤ 383`. -/
def smallMembers : List ℕ := chainMembers seedList smallTable

/-- Check that each entry `(p, a, b, c)` in a chain is a valid distinct-triple prime step. -/
def checkChain (acc : List ℕ) : List (ℕ × ℕ × ℕ × ℕ) → Bool
  | [] => true
  | (p, a, b, c) :: rest =>
    decide (a < b ∧ b < c ∧ a + b + c = p) &&
    isPrimeSmall p &&
    memNat a acc && memNat b acc && memNat c acc &&
    checkChain (p :: acc) rest

/-- Check that every prime `p < m` outside `{2, 13, 17}` belongs to `members`. -/
def checkSmallUpTo (members : List ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 =>
    (decide (n ≤ 2 ∨ n = 13 ∨ n = 17) ||
     memNat n members || (isPrimeSmall n == false)) &&
    checkSmallUpTo members n

def evenPairChunk_0 : List (ℕ × ℕ) := [
  (3, 19), (5, 19), (3, 23), (5, 23), (7, 23), (3, 29), (3, 31), (5, 31),
  (7, 31), (3, 37), (5, 37), (3, 41), (3, 43), (5, 43), (3, 47), (5, 47),
  (7, 47), (3, 53), (5, 53), (7, 53), (3, 59), (3, 61), (5, 61), (7, 61),
  (3, 67), (5, 67), (3, 71), (3, 73), (5, 73), (7, 73), (3, 79), (5, 79),
  (3, 83), (5, 83), (7, 83), (3, 89), (5, 89), (7, 89), (19, 79), (3, 97)
]

def evenPairChunk_1 : List (ℕ × ℕ) := [
  (5, 97), (3, 101), (3, 103), (5, 103), (3, 107), (3, 109), (5, 109), (3, 113),
  (5, 113), (7, 113), (19, 103), (11, 113), (19, 107), (19, 109), (3, 127), (5, 127),
  (3, 131), (5, 131), (7, 131), (3, 137), (3, 139), (5, 139), (7, 139), (11, 137),
  (11, 139), (3, 149), (3, 151), (5, 151), (7, 151), (3, 157), (5, 157), (7, 157),
  (3, 163), (5, 163), (3, 167), (5, 167), (7, 167), (3, 173), (5, 173), (7, 173)
]

def evenPairChunk_2 : List (ℕ × ℕ) := [
  (3, 179), (3, 181), (5, 181), (7, 181), (11, 179), (11, 181), (3, 191), (3, 193),
  (5, 193), (3, 197), (3, 199), (5, 199), (7, 199), (11, 197), (11, 199), (19, 193),
  (3, 211), (5, 211), (7, 211), (23, 197), (11, 211), (31, 193), (3, 223), (5, 223),
  (3, 227), (3, 229), (5, 229), (3, 233), (5, 233), (7, 233), (3, 239), (3, 241),
  (5, 241), (7, 241), (11, 239), (11, 241), (3, 251), (5, 251), (7, 251), (3, 257)
]

def evenPairChunk_3 : List (ℕ × ℕ) := [
  (5, 257), (7, 257), (3, 263), (5, 263), (7, 263), (3, 269), (3, 271), (5, 271),
  (7, 271), (3, 277), (5, 277), (3, 281), (3, 283), (5, 283), (7, 283), (11, 281),
  (11, 283), (3, 293), (5, 293), (7, 293), (19, 283), (11, 293), (23, 283), (31, 277),
  (3, 307), (5, 307), (3, 311), (3, 313), (5, 313), (3, 317), (5, 317), (7, 317),
  (19, 307), (11, 317), (19, 311), (19, 313), (3, 331), (5, 331), (7, 331), (3, 337)
]

def evenPairChunk_4 : List (ℕ × ℕ) := [
  (5, 337), (7, 337), (29, 317), (11, 337), (3, 347), (3, 349), (5, 349), (3, 353),
  (5, 353), (7, 353), (3, 359), (5, 359), (7, 359), (19, 349), (11, 359), (19, 353),
  (37, 337), (23, 353), (19, 359), (31, 349), (23, 359), (31, 353), (37, 349), (29, 359),
  (31, 359), (43, 349), (41, 353), (37, 359), (61, 337), (41, 359), (43, 359), (67, 337),
  (47, 359), (59, 349), (61, 349), (53, 359), (61, 353), (67, 349), (59, 359), (61, 359)
]

def evenPairChunk_5 : List (ℕ × ℕ) := [
  (73, 349), (71, 353), (67, 359), (79, 349), (71, 359), (73, 359), (97, 337), (83, 353),
  (79, 359), (103, 337), (83, 359), (97, 347), (97, 349), (89, 359), (97, 353), (103, 349),
  (101, 353), (97, 359), (109, 349), (101, 359), (103, 359), (127, 337), (107, 359), (109, 359),
  (139, 331), (113, 359), (127, 347), (127, 349), (131, 347), (127, 353), (151, 331), (131, 353),
  (127, 359), (139, 349), (131, 359), (139, 353), (157, 337), (137, 359), (139, 359), (151, 349)
]

def evenPairChunk_6 : List (ℕ × ℕ) := [
  (149, 353), (151, 353), (157, 349), (149, 359), (151, 359), (163, 349), (167, 347), (157, 359),
  (181, 337), (167, 353), (163, 359), (193, 331), (167, 359), (179, 349), (181, 349), (173, 359),
  (181, 353), (199, 337), (179, 359), (181, 359), (193, 349), (191, 353), (193, 353), (199, 349),
  (191, 359), (193, 359), (223, 331), (197, 359), (199, 359), (211, 349), (251, 311), (211, 353),
  (229, 337), (251, 317), (211, 359), (223, 349), (227, 347), (223, 353), (229, 349), (227, 353)
]

def evenPairChunk_7 : List (ℕ × ℕ) := [
  (223, 359), (271, 313), (227, 359), (229, 359), (241, 349), (233, 359), (241, 353), (283, 313),
  (239, 359), (241, 359), (271, 331), (251, 353), (257, 349), (271, 337), (251, 359), (263, 349),
  (277, 337), (257, 359), (269, 349), (271, 349), (263, 359), (271, 353), (277, 349), (269, 359),
  (271, 359), (283, 349), (281, 353), (277, 359), (307, 331), (281, 359), (283, 359), (307, 337),
  (293, 353), (311, 337), (313, 337), (293, 359), (307, 347), (307, 349), (311, 347), (307, 353)
]

def evenPairChunk_8 : List (ℕ × ℕ) := [
  (313, 349), (311, 353), (307, 359), (331, 337), (311, 359), (313, 359)
]

/-- Shallow chunked list of 326 even pair-sum witnesses for `e = 22, 24, ..., 672`. -/
def evenPairChunks : List (List (ℕ × ℕ)) := [evenPairChunk_0, evenPairChunk_1, evenPairChunk_2, evenPairChunk_3, evenPairChunk_4, evenPairChunk_5, evenPairChunk_6, evenPairChunk_7, evenPairChunk_8]

/-- Check a single chunk of even pair-sum witnesses starting at `e`. -/
def checkEvenPairs (members : List ℕ) (e : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (a, b) :: rest =>
    decide (a < b ∧ b ≤ 359 ∧ a + b = e) &&
    memNat a members && memNat b members &&
    checkEvenPairs members (e + 2) rest

/-- Total number of pairs across all chunks. -/
def pairChunksLen : List (List (ℕ × ℕ)) → ℕ
  | [] => 0
  | chunk :: rest => chunk.length + pairChunksLen rest

/-- Check all chunks of even pair-sum witnesses sequentially starting at `e`. -/
def checkEvenPairChunks (members : List ℕ) (e : ℕ) : List (List (ℕ × ℕ)) → Bool
  | [] => true
  | chunk :: rest =>
    checkEvenPairs members e chunk &&
    checkEvenPairChunks members (e + 2 * chunk.length) rest

/-- 61-prime ladder after `367` with gaps in `[22, 650]` reaching `39581`. -/
def ladderTail : List ℕ := [
  1013, 1663, 2311, 2957, 3607, 4253, 4903, 5531, 6173, 6823,
  7459, 8101, 8747, 9397, 10039, 10687, 11329, 11971, 12619, 13267,
  13913, 14563, 15199, 15823, 16453, 17099, 17749, 18397, 19037, 19687,
  20333, 20983, 21617, 22259, 22907, 23557, 24203, 24851, 25471, 26119,
  26759, 27409, 28057, 28703, 29347, 29989, 30637, 31277, 31907, 32537,
  33181, 33829, 34471, 35117, 35759, 36389, 37039, 37663, 38303, 38953,
  39581
]

/-- Check primality, parity, step bounds `[22, 650]`, and top coverage `≥ 40000` of a prime ladder. -/
def checkLadderFrom (prev : ℕ) : List ℕ → Bool
  | [] => decide (40000 ≤ prev + 672)
  | c :: rest =>
    isPrimeSmall c &&
    decide (367 ≤ c ∧ c % 2 = 1 ∧ prev + 22 ≤ c ∧ c ≤ prev + 650) &&
    checkLadderFrom c rest

/-- Every seed element lies in `stage {3, 5, 7, 11} 0` and in `stage {3, 5, 7, 11} x`. -/
theorem seedList_in_stage :
    ∀ x ∈ seedList, x ∈ stage {3, 5, 7, 11} 0 ∧ x ∈ stage {3, 5, 7, 11} x := by
  intro x hx
  have h0 : x ∈ stage {3, 5, 7, 11} 0 := by
    simp only [seedList, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide
  exact ⟨h0, mem_stage_mono (Nat.zero_le x) h0⟩

/-- Soundness of `checkChain`: every member added along a valid chain enters both `stage ... (k + entries.length)` and `stage ... x`. -/
theorem checkChain_sound :
    ∀ (entries : List (ℕ × ℕ × ℕ × ℕ)) (acc : List ℕ) (k : ℕ),
      checkChain acc entries = true →
      (∀ x ∈ acc, x ∈ stage {3, 5, 7, 11} k ∧ x ∈ stage {3, 5, 7, 11} x) →
      ∀ x ∈ chainMembers acc entries,
        x ∈ stage {3, 5, 7, 11} (k + entries.length) ∧ x ∈ stage {3, 5, 7, 11} x := by
  intro entries
  induction entries with
  | nil =>
    intro acc k _ hacc x hx
    simpa only [chainMembers, List.length_nil, Nat.add_zero] using hacc x hx
  | cons entry rest ih =>
    rcases entry with ⟨p, a, b, c⟩
    intro acc k hchk hacc x hx
    simp only [checkChain, Bool.and_eq_true, and_assoc, decide_eq_true_eq] at hchk
    rcases hchk with ⟨hab, hbc, hsum, hp_b, ha_b, hb_b, hc_b, hrest⟩
    have hp : Nat.Prime p := isPrimeSmall_sound p hp_b
    have ha_acc := hacc a (memNat_sound ha_b)
    have hb_acc := hacc b (memNat_sound hb_b)
    have hc_acc := hacc c (memNat_sound hc_b)
    have hp_k1 : p ∈ stage {3, 5, 7, 11} (k + 1) :=
      mem_stage_of_distinct_prime_sum_thm {3, 5, 7, 11} k a b c p ha_acc.1 hb_acc.1 hc_acc.1
        (by omega) (by omega) (by omega) hp hsum.symm
    have hp2 : 2 ≤ p := hp.two_le
    have ha_pm1 : a ∈ stage {3, 5, 7, 11} (p - 1) := mem_stage_mono (by omega) ha_acc.2
    have hb_pm1 : b ∈ stage {3, 5, 7, 11} (p - 1) := mem_stage_mono (by omega) hb_acc.2
    have hc_pm1 : c ∈ stage {3, 5, 7, 11} (p - 1) := mem_stage_mono (by omega) hc_acc.2
    have hp_self : p ∈ stage {3, 5, 7, 11} p := by
      have h1 := mem_stage_of_distinct_prime_sum_thm {3, 5, 7, 11} (p - 1) a b c p
        ha_pm1 hb_pm1 hc_pm1 (by omega) (by omega) (by omega) hp hsum.symm
      have heq : p - 1 + 1 = p := by omega
      rw [heq] at h1
      exact h1
    have hacc' : ∀ y ∈ p :: acc,
        y ∈ stage {3, 5, 7, 11} (k + 1) ∧ y ∈ stage {3, 5, 7, 11} y := by
      intro y hy
      rw [List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact ⟨hp_k1, hp_self⟩
      · have h := hacc y hy
        exact ⟨mem_stage_mono (by omega) h.1, h.2⟩
    have hres := ih (p :: acc) (k + 1) hrest hacc' x hx
    have hlen : k + 1 + rest.length = k + (rest.length + 1) := by omega
    rw [List.length_cons, ← hlen]
    exact hres

/-- Kernel verification of `smallTable`. -/
theorem smallTable_ok : checkChain seedList smallTable = true := by
  decide +kernel

/-- Length of `smallTable`. -/
theorem smallTable_len : smallTable.length = 69 := rfl

/-- Every element of `smallMembers` lies in `stage {3, 5, 7, 11} k` for all `k ≥ 69` and in `stage {3, 5, 7, 11} x`. -/
theorem smallMembers_in_stage (k : ℕ) (hk : 69 ≤ k) :
    ∀ x ∈ smallMembers, x ∈ stage {3, 5, 7, 11} k ∧ x ∈ stage {3, 5, 7, 11} x := by
  intro x hx
  have h := checkChain_sound smallTable seedList 0 smallTable_ok seedList_in_stage x hx
  have hlen : 0 + smallTable.length = 69 := by rw [smallTable_len]
  generalize 0 + smallTable.length = m at h hlen
  exact ⟨mem_stage_mono (by omega : m ≤ k) h.1, h.2⟩

/-- Soundness of `checkSmallUpTo`. -/
theorem checkSmallUpTo_sound (members : List ℕ) :
    ∀ (m : ℕ), checkSmallUpTo members m = true →
      ∀ p < m, p ≤ 40000 → Nat.Prime p → p ≠ 2 → p ≠ 13 → p ≠ 17 → p ∈ members := by
  intro m
  induction m with
  | zero =>
    intro _ p hp
    omega
  | succ m ih =>
    intro h p hp hle hprime h2 h13 h17
    simp only [checkSmallUpTo, Bool.and_eq_true, Bool.or_eq_true, or_assoc, beq_iff_eq,
      decide_eq_true_eq] at h
    rcases h with ⟨hcur, hrest⟩
    by_cases hpeq : p = m
    · subst hpeq
      have hge2 := hprime.two_le
      rcases hcur with hle2 | h13' | h17' | hmem | hnp
      · omega
      · exact absurd h13' h13
      · exact absurd h17' h17
      · exact memNat_sound hmem
      · have htrue := isPrimeSmall_complete hprime hle
        rw [htrue] at hnp
        exact Bool.noConfusion hnp
    · exact ih hrest p (by omega) hle hprime h2 h13 h17

/-- Kernel verification that `smallMembers` contains every eligible prime `p ≤ 383`. -/
theorem smallMembers_complete_ok : checkSmallUpTo smallMembers 384 = true := by
  decide +kernel

/-- Soundness of `checkEvenPairs`. -/
theorem checkEvenPairs_sound (members : List ℕ) :
    ∀ (ws : List (ℕ × ℕ)) (start : ℕ),
      checkEvenPairs members start ws = true →
      ∀ k < ws.length,
        ∃ a b : ℕ, a ∈ members ∧ b ∈ members ∧ a < b ∧ b ≤ 359 ∧ a + b = start + 2 * k := by
  intro ws
  induction ws with
  | nil =>
    intro start _ k hk
    simp only [List.length_nil] at hk
    omega
  | cons w rest ih =>
    rcases w with ⟨a, b⟩
    intro start hchk k hk
    simp only [checkEvenPairs, Bool.and_eq_true, and_assoc, decide_eq_true_eq] at hchk
    rcases hchk with ⟨hab, hb359, hsum, ha_b, hb_b, hrest⟩
    cases k with
    | zero =>
      exact ⟨a, b, memNat_sound ha_b, memNat_sound hb_b, hab, hb359, by omega⟩
    | succ k' =>
      simp only [List.length_cons] at hk
      obtain ⟨a', b', ha', hb', hlt', hb'359, hsum'⟩ := ih (start + 2) hrest k' (by omega)
      exact ⟨a', b', ha', hb', hlt', hb'359, by omega⟩

/-- Soundness of `checkEvenPairChunks`. -/
theorem checkEvenPairChunks_sound (members : List ℕ) :
    ∀ (chunks : List (List (ℕ × ℕ))) (start : ℕ),
      checkEvenPairChunks members start chunks = true →
      ∀ k < pairChunksLen chunks,
        ∃ a b : ℕ, a ∈ members ∧ b ∈ members ∧ a < b ∧ b ≤ 359 ∧ a + b = start + 2 * k := by
  intro chunks
  induction chunks with
  | nil =>
    intro start _ k hk
    simp only [pairChunksLen] at hk
    omega
  | cons chunk rest ih =>
    intro start hchk k hk
    simp only [checkEvenPairChunks, Bool.and_eq_true] at hchk
    simp only [pairChunksLen] at hk
    rcases hchk with ⟨hchunk, hrest⟩
    by_cases hk1 : k < chunk.length
    · exact checkEvenPairs_sound members chunk start hchunk k hk1
    · obtain ⟨a, b, ha, hb, hab, hb359, hsum⟩ :=
        ih (start + 2 * chunk.length) hrest (k - chunk.length) (by omega)
      exact ⟨a, b, ha, hb, hab, hb359, by omega⟩

/-- Kernel verification of `evenPairChunks`. -/
theorem evenPairChunks_ok : checkEvenPairChunks smallMembers 22 evenPairChunks = true := by
  decide +kernel

/-- Total length of `evenPairChunks`. -/
theorem evenPairChunks_len : pairChunksLen evenPairChunks = 326 := rfl

/-- Every even integer `e ∈ [22, 672]` is a sum `a + b` with `a < b ≤ 359` in `smallMembers`. -/
theorem even_pair_sum_22_672 (e : ℕ) (heven : e % 2 = 0) (hlo : 22 ≤ e) (hhi : e ≤ 672) :
    ∃ a b : ℕ, a ∈ smallMembers ∧ b ∈ smallMembers ∧ a < b ∧ b ≤ 359 ∧ a + b = e := by
  have hk : (e - 22) / 2 < pairChunksLen evenPairChunks := by
    rw [evenPairChunks_len]
    omega
  obtain ⟨a, b, ha, hb, hab, hb359, hsum⟩ :=
    checkEvenPairChunks_sound smallMembers evenPairChunks 22 evenPairChunks_ok ((e - 22) / 2) hk
  exact ⟨a, b, ha, hb, hab, hb359, by omega⟩

/-- Simultaneous stage-membership and interval-coverage induction for a valid prime ladder. -/
theorem checkLadderFrom_cover :
    ∀ (ls : List ℕ) (prev k n : ℕ),
      checkLadderFrom prev ls = true →
      69 ≤ k →
      367 ≤ prev → prev % 2 = 1 →
      prev ∈ stage {3, 5, 7, 11} k →
      prev + 22 ≤ n → n ≤ 40000 →
      ∃ c : ℕ, 367 ≤ c ∧ c % 2 = 1 ∧
        c ∈ stage {3, 5, 7, 11} (k + ls.length) ∧
        c + 22 ≤ n ∧ n ≤ c + 672 := by
  intro ls
  induction ls with
  | nil =>
    intro prev k n hchk _ h367 hodd hmem hlo hhi
    simp only [checkLadderFrom, decide_eq_true_eq] at hchk
    exact ⟨prev, h367, hodd, by simpa only [List.length_nil, Nat.add_zero] using hmem, hlo, by omega⟩
  | cons c rest ih =>
    intro prev k n hchk hk h367 hodd hmem hlo hhi
    simp only [checkLadderFrom, Bool.and_eq_true, and_assoc, decide_eq_true_eq] at hchk
    rcases hchk with ⟨hc_prime_b, hc367, hcodd, hgap_lo, hgap_hi, hrest⟩
    by_cases hn : n ≤ prev + 672
    · exact ⟨prev, h367, hodd,
        mem_stage_mono (by omega : k ≤ k + (c :: rest).length) hmem, hlo, hn⟩
    · have hc_prime : Nat.Prime c := isPrimeSmall_sound c hc_prime_b
      have hdiff_even : (c - prev) % 2 = 0 := by omega
      obtain ⟨a, b, ha_mem, hb_mem, hab, hb359, hab_sum⟩ :=
        even_pair_sum_22_672 (c - prev) hdiff_even (by omega) (by omega)
      have ha_st : a ∈ stage {3, 5, 7, 11} k :=
        (smallMembers_in_stage k hk a ha_mem).1
      have hb_st : b ∈ stage {3, 5, 7, 11} k :=
        (smallMembers_in_stage k hk b hb_mem).1
      have hc_st : c ∈ stage {3, 5, 7, 11} (k + 1) :=
        mem_stage_of_distinct_prime_sum_thm {3, 5, 7, 11} k a b prev c ha_st hb_st hmem
          (by omega) (by omega) (by omega) hc_prime (by omega)
      obtain ⟨c', hc'367, hc'odd, hc'mem, hc'lo, hc'hi⟩ :=
        ih c (k + 1) n hrest (by omega) hc367 hcodd hc_st (by omega) hhi
      have hlen : k + 1 + rest.length = k + (rest.length + 1) := by omega
      rw [List.length_cons, ← hlen]
      exact ⟨c', hc'367, hc'odd, hc'mem, hc'lo, hc'hi⟩

/-- Kernel verification of `ladderTail`. -/
theorem ladderTail_ok : checkLadderFrom 367 ladderTail = true := by
  decide +kernel

/-- Length of `ladderTail`. -/
theorem ladderTail_len : ladderTail.length = 61 := rfl

/-- Parameterized base coverage helper keeping all stage indices symbolic during elaboration. -/
theorem base_40000_complete_aux (k0 k1 M : ℕ) (hk0 : k0 = 69) (hk1 : k1 = 130) (hM : M = 40000) :
    ∀ p : ℕ, p ≤ 40000 → Nat.Prime p → p ≠ 2 → p ≠ 13 → p ≠ 17 →
      p ∈ stage {3, 5, 7, 11} p ∧ p ∈ stage {3, 5, 7, 11} M := by
  intro p hle hp h2 h13 h17
  by_cases hsmall : p ≤ 383
  · have hmem : p ∈ smallMembers :=
      checkSmallUpTo_sound smallMembers 384 smallMembers_complete_ok p (by omega) hle hp h2 h13 h17
    have hst := smallMembers_in_stage M (by omega) p hmem
    exact ⟨hst.2, hst.1⟩
  · have hge389 : 389 ≤ p := by
      by_contra hlt
      have htrue : isPrimeSmall p = true := isPrimeSmall_complete hp hle
      have hcases : p = 384 ∨ p = 385 ∨ p = 386 ∨ p = 387 ∨ p = 388 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl <;> exact Bool.noConfusion htrue
    have h367_mem : 367 ∈ smallMembers := memNat_sound (by decide +kernel : memNat 367 smallMembers = true)
    have h367_st : 367 ∈ stage {3, 5, 7, 11} k0 := (smallMembers_in_stage k0 (by omega) 367 h367_mem).1
    obtain ⟨c, hc367, hcodd, hc_st, hclo, hchi⟩ :=
      checkLadderFrom_cover ladderTail 367 k0 p ladderTail_ok
        (by omega) (Nat.le_refl 367) (by decide) h367_st (by omega) hle
    have hc_k1 : c ∈ stage {3, 5, 7, 11} k1 := by
      have hle_k : k0 + ladderTail.length ≤ k1 := by
        rw [ladderTail_len]
        omega
      exact mem_stage_mono hle_k hc_st
    have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left h2
    obtain ⟨a, b, ha_mem, hb_mem, hab, hb359, hab_sum⟩ :=
      even_pair_sum_22_672 (p - c) (by omega) (by omega) (by omega)
    have ha_k1 : a ∈ stage {3, 5, 7, 11} k1 := (smallMembers_in_stage k1 (by omega) a ha_mem).1
    have hb_k1 : b ∈ stage {3, 5, 7, 11} k1 := (smallMembers_in_stage k1 (by omega) b hb_mem).1
    have hp_k1_succ : p ∈ stage {3, 5, 7, 11} (k1 + 1) :=
      mem_stage_of_distinct_prime_sum_thm {3, 5, 7, 11} k1 a b c p ha_k1 hb_k1 hc_k1
        (by omega) (by omega) (by omega) hp (by omega)
    exact ⟨mem_stage_mono (by omega) hp_k1_succ,
      mem_stage_mono (by omega) hp_k1_succ⟩

/-- Unconditional base coverage through `40000`: every prime `p ≤ 40000` outside `{2, 13, 17}` enters both `stage {3, 5, 7, 11} p` and `stage {3, 5, 7, 11} 40000`. -/
theorem base_40000_complete_thm :
    ∀ p : ℕ, p ≤ 40000 → Nat.Prime p → p ≠ 2 → p ≠ 13 → p ≠ 17 →
      p ∈ stage {3, 5, 7, 11} p ∧ p ∈ stage {3, 5, 7, 11} 40000 := by
  exact base_40000_complete_aux 69 130 40000 rfl rfl rfl

end Erdos471

end
