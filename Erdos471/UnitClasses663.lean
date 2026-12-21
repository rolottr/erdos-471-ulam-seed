module

public import Erdos471.Base40000

/-!
# Coverage of All 384 Unit Residue Classes Modulo `663`

Generated deterministically by `scripts/gen_tables.py`. Exhibits for every unit residue
`r < 663` (`Nat.Coprime r 663`) a prime `a` with `3 < a ≤ 19000`, `a % 663 = r`, and
`a ∈ stage {3, 5, 7, 11} a`. The 663-entry table is stored in shallow chunks of at most 40
entries so elaboration and kernel reduction stay well below default recursion limits.
-/

@[expose] public section

namespace Erdos471

def reps663Chunk_0 : List (ℕ) := [
  0, 1327, 4643, 0, 1993, 5, 0, 7, 1997, 0,
  673, 11, 0, 0, 677, 0, 3331, 0, 0, 19,
  683, 0, 2011, 23, 0, 2677, 0, 0, 691, 29,
  0, 31, 3347, 0, 0, 1361, 0, 37, 701, 0
]

def reps663Chunk_1 : List (ℕ) := [
  2029, 41, 0, 43, 3359, 0, 709, 47, 0, 4027,
  2039, 0, 0, 53, 0, 1381, 719, 0, 3373, 59,
  0, 61, 4703, 0, 727, 0, 0, 67, 0, 0,
  733, 71, 0, 73, 2063, 0, 739, 2729, 0, 79
]

def reps663Chunk_2 : List (ℕ) := [
  743, 0, 4723, 83, 0, 0, 6053, 0, 751, 89,
  0, 0, 2081, 0, 757, 4073, 0, 97, 761, 0,
  2089, 101, 0, 103, 0, 0, 769, 107, 0, 109,
  773, 0, 6079, 113, 0, 2767, 10061, 0, 3433, 0
]

def reps663Chunk_3 : List (ℕ) := [
  0, 1447, 2111, 0, 787, 1451, 0, 127, 8747, 0,
  0, 131, 0, 1459, 797, 0, 0, 137, 0, 139,
  2129, 0, 2131, 0, 0, 1471, 809, 0, 811, 149,
  0, 151, 2141, 0, 2143, 1481, 0, 157, 821, 0
]

def reps663Chunk_4 : List (ℕ) := [
  823, 1487, 0, 163, 827, 0, 829, 167, 0, 0,
  0, 0, 2161, 173, 0, 4153, 839, 0, 15427, 179,
  0, 181, 0, 0, 3499, 1511, 0, 0, 7481, 0,
  853, 191, 0, 193, 857, 0, 859, 197, 0, 199
]

def reps663Chunk_5 : List (ℕ) := [
  863, 0, 3517, 5507, 0, 1531, 6173, 0, 0, 2861,
  0, 211, 3527, 0, 877, 5519, 0, 1543, 881, 0,
  883, 0, 0, 223, 887, 0, 3541, 227, 0, 229,
  4871, 0, 2221, 233, 0, 2887, 4877, 0, 0, 239
]

def reps663Chunk_6 : List (ℕ) := [
  0, 241, 3557, 0, 907, 1571, 0, 0, 911, 0,
  2239, 251, 0, 1579, 2243, 0, 919, 257, 0, 5563,
  0, 0, 2251, 263, 0, 2917, 929, 0, 3583, 269,
  0, 271, 0, 0, 937, 1601, 0, 277, 941, 0
]

def reps663Chunk_7 : List (ℕ) := [
  2269, 281, 0, 283, 947, 0, 0, 1613, 0, 0,
  953, 0, 2281, 293, 0, 1621, 4937, 0, 2287, 0,
  0, 1627, 3617, 0, 967, 2957, 0, 307, 971, 0,
  4951, 311, 0, 313, 977, 0, 3631, 317, 0, 2971
]

def reps663Chunk_8 : List (ℕ) := [
  983, 0, 2311, 0, 0, 0, 4967, 0, 991, 6959,
  0, 331, 4973, 0, 997, 5639, 0, 337, 0, 0,
  0, 1667, 0, 1669, 2333, 0, 1009, 347, 0, 349,
  1013, 0, 2341, 353, 0, 5659, 1019, 0, 1021, 359
]

def reps663Chunk_9 : List (ℕ) := [
  0, 4339, 2351, 0, 0, 5669, 0, 367, 1031, 0,
  1033, 1697, 0, 373, 0, 0, 1039, 0, 0, 379,
  5021, 0, 2371, 383, 0, 3037, 1049, 0, 1051, 389,
  0, 0, 2381, 0, 2383, 1721, 0, 397, 1061, 0
]

def reps663Chunk_10 : List (ℕ) := [
  1063, 401, 0, 0, 2393, 0, 1069, 1733, 0, 409,
  2399, 0, 3727, 4391, 0, 1741, 0, 0, 3733, 419,
  0, 421, 2411, 0, 1087, 0, 0, 1753, 1091, 0,
  1093, 431, 0, 433, 1097, 0, 5077, 3089, 0, 439
]

def reps663Chunk_11 : List (ℕ) := [
  1103, 0, 0, 443, 0, 4423, 1109, 0, 2437, 449,
  0, 1777, 2441, 0, 1117, 0, 0, 457, 2447, 0,
  1123, 461, 0, 463, 3779, 0, 1129, 467, 0, 3121,
  2459, 0, 5113, 4451, 0, 1801, 0, 0, 2467, 479
]

def reps663Chunk_12 : List (ℕ) := [
  0, 0, 3797, 0, 2473, 1811, 0, 487, 1151, 0,
  1153, 491, 0, 0, 0, 0, 7789, 1823, 0, 499,
  1163, 0, 6469, 503, 0, 1831, 3821, 0, 1171, 509,
  0, 3163, 5153, 0, 2503, 3167, 0, 3169, 1181, 0
]

def reps663Chunk_13 : List (ℕ) := [
  0, 521, 0, 523, 1187, 0, 5167, 0, 0, 3181,
  1193, 0, 2521, 0, 0, 1861, 3851, 0, 1201, 3191,
  0, 541, 2531, 0, 0, 1871, 0, 547, 3863, 0,
  1213, 1877, 0, 1879, 1217, 0, 5197, 557, 0, 0
]

def reps663Chunk_14 : List (ℕ) := [
  1223, 0, 2551, 563, 0, 3217, 1229, 0, 1231, 569,
  0, 571, 0, 0, 1237, 1901, 0, 577, 0, 0,
  6547, 1907, 0, 4561, 6551, 0, 1249, 587, 0, 4567,
  2579, 0, 3907, 593, 0, 0, 1259, 0, 0, 599
]

def reps663Chunk_15 : List (ℕ) := [
  0, 601, 2591, 0, 2593, 1931, 0, 607, 3923, 0,
  6577, 0, 0, 613, 1277, 0, 1279, 617, 0, 619,
  1283, 0, 9241, 1949, 0, 1951, 1289, 0, 1291, 0,
  0, 631, 2621, 0, 1297, 5939, 0, 0, 1301, 0
]

def reps663Chunk_16 : List (ℕ) := [
  1303, 641, 0, 643, 1307, 0, 0, 647, 0, 3301,
  0, 0, 3967, 653, 0, 3307, 1319, 0, 1321, 659,
  0, 661, 5303
]

/-- Shallow chunked table of length `663` storing the smallest prime in `(3, 19000]` for each unit residue modulo `663` (and `0` for non-units). -/
def reps663Chunks : List (List ℕ) := [reps663Chunk_0, reps663Chunk_1, reps663Chunk_2, reps663Chunk_3, reps663Chunk_4, reps663Chunk_5, reps663Chunk_6, reps663Chunk_7, reps663Chunk_8, reps663Chunk_9, reps663Chunk_10, reps663Chunk_11, reps663Chunk_12, reps663Chunk_13, reps663Chunk_14, reps663Chunk_15, reps663Chunk_16]

/-- Check every unit residue entry in a single slice starting at residue `r`. -/
def checkReps663 (r : ℕ) : List ℕ → Bool
  | [] => true
  | a :: rest =>
    (if Nat.gcd r 663 == 1 then
      decide (3 < a ∧ a ≤ 19000 ∧ a % 663 = r) && isPrimeSmall a
     else true) &&
    checkReps663 (r + 1) rest

/-- Total number of entries across all chunks. -/
def natChunksLen : List (List ℕ) → ℕ
  | [] => 0
  | chunk :: rest => chunk.length + natChunksLen rest

/-- Check all chunks of `reps663Chunks` sequentially starting at residue `r`. -/
def checkReps663Chunks (r : ℕ) : List (List ℕ) → Bool
  | [] => true
  | chunk :: rest =>
    checkReps663 r chunk &&
    checkReps663Chunks (r + chunk.length) rest

/-- Soundness of `checkReps663`. -/
theorem checkReps663_sound :
    ∀ (ls : List ℕ) (start : ℕ),
      checkReps663 start ls = true →
      ∀ k < ls.length, Nat.Coprime (start + k) 663 →
        ∃ a : ℕ, 3 < a ∧ a ≤ 19000 ∧ Nat.Prime a ∧ a % 663 = start + k := by
  intro ls
  induction ls with
  | nil =>
    intro start _ k hk
    simp only [List.length_nil] at hk
    omega
  | cons a rest ih =>
    intro start hchk k hk hcop
    simp only [checkReps663, Bool.and_eq_true] at hchk
    rcases hchk with ⟨hcur, hrest⟩
    cases k with
    | zero =>
      have hgcd : Nat.gcd start 663 = 1 :=
        Nat.coprime_iff_gcd_eq_one.mp (by simpa only [Nat.add_zero] using hcop)
      simp only [hgcd, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, and_assoc,
        decide_eq_true_eq] at hcur
      rcases hcur with ⟨ha3, ha19000, hamod, hap_b⟩
      exact ⟨a, ha3, ha19000, isPrimeSmall_sound a hap_b, by omega⟩
    | succ k' =>
      simp only [List.length_cons] at hk
      have hcop' : Nat.Coprime (start + 1 + k') 663 := by
        have heq : start + 1 + k' = start + (k' + 1) := by omega
        rw [heq]
        exact hcop
      obtain ⟨a', ha3, ha19000, hap, hamod⟩ := ih (start + 1) hrest k' (by omega) hcop'
      exact ⟨a', ha3, ha19000, hap, by omega⟩

/-- Soundness of `checkReps663Chunks`. -/
theorem checkReps663Chunks_sound :
    ∀ (chunks : List (List ℕ)) (start : ℕ),
      checkReps663Chunks start chunks = true →
      ∀ k < natChunksLen chunks, Nat.Coprime (start + k) 663 →
        ∃ a : ℕ, 3 < a ∧ a ≤ 19000 ∧ Nat.Prime a ∧ a % 663 = start + k := by
  intro chunks
  induction chunks with
  | nil =>
    intro start _ k hk
    simp only [natChunksLen] at hk
    omega
  | cons chunk rest ih =>
    intro start hchk k hk hcop
    simp only [checkReps663Chunks, Bool.and_eq_true] at hchk
    simp only [natChunksLen] at hk
    rcases hchk with ⟨hchunk, hrest⟩
    by_cases hk1 : k < chunk.length
    · exact checkReps663_sound chunk start hchunk k hk1 hcop
    · have hcop' : Nat.Coprime (start + chunk.length + (k - chunk.length)) 663 := by
        have heq : start + chunk.length + (k - chunk.length) = start + k := by omega
        rw [heq]
        exact hcop
      obtain ⟨a, ha3, ha19000, hap, hamod⟩ :=
        ih (start + chunk.length) hrest (k - chunk.length) (by omega) hcop'
      exact ⟨a, ha3, ha19000, hap, by omega⟩

/-- Kernel verification of `reps663Chunks`. -/
theorem reps663Chunks_ok : checkReps663Chunks 0 reps663Chunks = true := by
  decide +kernel

/-- Total length of `reps663Chunks`. -/
theorem reps663Chunks_len : natChunksLen reps663Chunks = 663 := rfl

/-- Every unit residue class modulo `663` has a prime representative `a ∈ (3, 19000]` lying in `stage {3, 5, 7, 11} a`. -/
theorem unit_classes_663_thm :
    ∀ r : ℕ, r < 663 → Nat.Coprime r 663 →
      ∃ a : ℕ, 3 < a ∧ a ≤ 19000 ∧ Nat.Prime a ∧ a % 663 = r ∧
        a ∈ stage {3, 5, 7, 11} a := by
  intro r hr hcop
  have hk : r < natChunksLen reps663Chunks := by
    rw [reps663Chunks_len]
    exact hr
  have hcop0 : Nat.Coprime (0 + r) 663 := by simpa only [Nat.zero_add] using hcop
  obtain ⟨a, ha3, ha19000, hap, hamod⟩ :=
    checkReps663Chunks_sound reps663Chunks 0 reps663Chunks_ok r hk hcop0
  have hamod' : a % 663 = r := by omega
  have ha2 : a ≠ 2 := by omega
  have ha13 : a ≠ 13 := by
    intro h
    rw [h] at hamod'
    have hgcd : Nat.gcd r 663 = 1 := Nat.coprime_iff_gcd_eq_one.mp hcop
    rw [← hamod'] at hgcd
    exact absurd hgcd (by decide)
  have ha17 : a ≠ 17 := by
    intro h
    rw [h] at hamod'
    have hgcd : Nat.gcd r 663 = 1 := Nat.coprime_iff_gcd_eq_one.mp hcop
    rw [← hamod'] at hgcd
    exact absurd hgcd (by decide)
  have hstage : a ∈ stage {3, 5, 7, 11} a :=
    (base_40000_complete_thm a (by omega) hap ha2 ha13 ha17).1
  exact ⟨a, ha3, ha19000, hap, hamod', hstage⟩

end Erdos471

end
