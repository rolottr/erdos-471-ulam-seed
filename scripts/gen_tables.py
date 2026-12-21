#!/usr/bin/env python3
"""Deterministic generator and verifier for the finite witness tables in Erdos471.

Emits:
  - Erdos471/Base40000.lean      (69 small prime witnesses <= 383, 326 even pair witnesses [22, 672]
                                  split into shallow chunks <= 40, and 61-prime ladder from 367 to
                                  39581 proving base_40000_complete_thm)
  - Erdos471/UnitClasses663.lean (663-entry table split into shallow chunks <= 40 of smallest prime
                                  reps in (3, 19000] for all 384 unit residue classes mod 663,
                                  proving unit_classes_663_thm)

Run with `--check` to verify the existing Lean files match the deterministic generator byte-for-byte.
"""

from pathlib import Path
import math
import sys

ROOT = Path(__file__).resolve().parent.parent
CHUNK_SIZE = 40


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n == 2:
        return True
    if n % 2 == 0:
        return False
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def build_tables():
    primes = [n for n in range(2, 40001) if is_prime(n)]

    # 1. Small primes <= 383 generated from {3, 5, 7, 11}
    acc = [3, 5, 7, 11]
    acc_set = set(acc)
    small_table = []
    for p in primes:
        if p > 383:
            break
        if p in (2, 13, 17) or p in acc_set:
            continue
        arr = sorted(acc_set)
        found = None
        for i, a in enumerate(arr):
            for b in arr[i + 1 :]:
                c = p - a - b
                if c <= b:
                    break
                if c in acc_set:
                    found = (p, a, b, c)
                    break
            if found is not None:
                break
        if found is None:
            raise SystemExit(f"missing witness for small prime {p}")
        small_table.append(found)
        acc.append(p)
        acc_set.add(p)

    if len(small_table) != 69 or len(acc) != 73 or 367 not in acc_set:
        raise SystemExit("unexpected small_table dimensions")

    # 2. Even pair sums in [22, 672] from distinct primes in acc with b <= 359
    small_359 = sorted(x for x in acc if x <= 359)
    small_359_set = set(small_359)
    even_pairs = []
    for e in range(22, 673, 2):
        found = None
        for a in small_359:
            b = e - a
            if b <= a:
                break
            if b in small_359_set:
                found = (a, b)
                break
        if found is None:
            raise SystemExit(f"missing even pair witness for {e}")
        even_pairs.append(found)

    if len(even_pairs) != 326:
        raise SystemExit("unexpected even_pairs length")

    # 3. Prime ladder starting after 367 with gaps in [22, 650] covering up to 40000
    ladder = [367]
    while ladder[-1] + 672 < 40000:
        cur = ladder[-1]
        cands = [p for p in primes if cur + 22 <= p <= cur + 650]
        if not cands:
            raise SystemExit(f"ladder stuck at {cur}")
        ladder.append(max(cands))
    ladder_tail = ladder[1:]

    if len(ladder_tail) != 61 or 69 + len(ladder_tail) > 388:
        raise SystemExit("unexpected ladder_tail length")

    # 4. Smallest prime representative in (3, 19000] for each unit residue mod 663
    reps663 = [0] * 663
    for r in range(663):
        if math.gcd(r, 663) == 1:
            for p in primes:
                if 3 < p <= 19000 and p % 663 == r:
                    reps663[r] = p
                    break
            if reps663[r] == 0:
                raise SystemExit(f"missing rep for residue {r}")

    return small_table, even_pairs, ladder_tail, reps663


def format_list(items, per_line, indent="  "):
    lines = []
    for i in range(0, len(items), per_line):
        chunk = ", ".join(items[i : i + per_line])
        suffix = "," if i + per_line < len(items) else ""
        lines.append(f"{indent}{chunk}{suffix}")
    return "\n".join(lines)


def format_chunks(items, chunk_size, per_line, prefix_name, elem_type):
    defs = []
    names = []
    for idx in range(0, len(items), chunk_size):
        cid = idx // chunk_size
        name = f"{prefix_name}_{cid}"
        names.append(name)
        sub = items[idx : idx + chunk_size]
        defs.append(
            f"def {name} : List ({elem_type}) := [\n{format_list(sub, per_line)}\n]"
        )
    return "\n\n".join(defs), names


def render_base40000(small_table, even_pairs, ladder_tail) -> str:
    st_items = [f"({p}, {a}, {b}, {c})" for (p, a, b, c) in small_table]
    ep_items = [f"({a}, {b})" for (a, b) in even_pairs]
    lt_items = [str(c) for c in ladder_tail]
    ep_defs, ep_names = format_chunks(ep_items, CHUNK_SIZE, 8, "evenPairChunk", "ℕ × ℕ")
    ep_list = ", ".join(ep_names)

    return f"""module

public import Erdos471.Defs
public import Erdos471.Primality

/-!
# Unconditional Base Coverage through `40000`

Generated deterministically by `scripts/gen_tables.py`. Proves unconditionally in Lean 4 that
every prime `p ≤ 40000` outside `{{2, 13, 17}}` lies in both `stage {{3, 5, 7, 11}} p` and
`stage {{3, 5, 7, 11}} 40000`.

The certificate avoids enumerating all 4,196 non-seed primes by using a three-layer structure:
1. All 69 non-seed usable primes `p ≤ 383` are verified directly by distinct-triple witnesses from
   `{{3, 5, 7, 11}}` (`smallTable`).
2. Every even integer `e ∈ [22, 672]` is exhibited as `a + b` with `a < b ≤ 359` in `smallMembers`
   (`evenPairChunks`, 326 pairs split into shallow chunks of at most 40 entries).
3. A 61-step prime ladder from `367` to `39581` with gaps in `[22, 650]` (`ladderTail`) climbs via
   `evenPairChunks` into `stage {{3, 5, 7, 11}} 130` and covers every prime `p ∈ [389, 40000]` in
   one additional step into `stage {{3, 5, 7, 11}} 131`.
-/

@[expose] public section

namespace Erdos471

/-- Computable list membership on `ℕ`. -/
def memNat (x : ℕ) : List ℕ → Bool
  | [] => false
  | y :: ys => (x == y) || memNat x ys

/-- Soundness of `memNat`. -/
theorem memNat_sound {{x : ℕ}} : ∀ {{ls : List ℕ}}, memNat x ls = true → x ∈ ls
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
{format_list(st_items, 4)}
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

/-- Check that every prime `p < m` outside `{{2, 13, 17}}` belongs to `members`. -/
def checkSmallUpTo (members : List ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 =>
    (decide (n ≤ 2 ∨ n = 13 ∨ n = 17) ||
     memNat n members || (isPrimeSmall n == false)) &&
    checkSmallUpTo members n

{ep_defs}

/-- Shallow chunked list of 326 even pair-sum witnesses for `e = 22, 24, ..., 672`. -/
def evenPairChunks : List (List (ℕ × ℕ)) := [{ep_list}]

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
{format_list(lt_items, 10)}
]

/-- Check primality, parity, step bounds `[22, 650]`, and top coverage `≥ 40000` of a prime ladder. -/
def checkLadderFrom (prev : ℕ) : List ℕ → Bool
  | [] => decide (40000 ≤ prev + 672)
  | c :: rest =>
    isPrimeSmall c &&
    decide (367 ≤ c ∧ c % 2 = 1 ∧ prev + 22 ≤ c ∧ c ≤ prev + 650) &&
    checkLadderFrom c rest

/-- Every seed element lies in `stage {{3, 5, 7, 11}} 0` and in `stage {{3, 5, 7, 11}} x`. -/
theorem seedList_in_stage :
    ∀ x ∈ seedList, x ∈ stage {{3, 5, 7, 11}} 0 ∧ x ∈ stage {{3, 5, 7, 11}} x := by
  intro x hx
  have h0 : x ∈ stage {{3, 5, 7, 11}} 0 := by
    simp only [seedList, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide
  exact ⟨h0, mem_stage_mono (Nat.zero_le x) h0⟩

/-- Soundness of `checkChain`: every member added along a valid chain enters both `stage ... (k + entries.length)` and `stage ... x`. -/
theorem checkChain_sound :
    ∀ (entries : List (ℕ × ℕ × ℕ × ℕ)) (acc : List ℕ) (k : ℕ),
      checkChain acc entries = true →
      (∀ x ∈ acc, x ∈ stage {{3, 5, 7, 11}} k ∧ x ∈ stage {{3, 5, 7, 11}} x) →
      ∀ x ∈ chainMembers acc entries,
        x ∈ stage {{3, 5, 7, 11}} (k + entries.length) ∧ x ∈ stage {{3, 5, 7, 11}} x := by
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
    have hp_k1 : p ∈ stage {{3, 5, 7, 11}} (k + 1) :=
      mem_stage_of_distinct_prime_sum_thm {{3, 5, 7, 11}} k a b c p ha_acc.1 hb_acc.1 hc_acc.1
        (by omega) (by omega) (by omega) hp hsum.symm
    have hp2 : 2 ≤ p := hp.two_le
    have ha_pm1 : a ∈ stage {{3, 5, 7, 11}} (p - 1) := mem_stage_mono (by omega) ha_acc.2
    have hb_pm1 : b ∈ stage {{3, 5, 7, 11}} (p - 1) := mem_stage_mono (by omega) hb_acc.2
    have hc_pm1 : c ∈ stage {{3, 5, 7, 11}} (p - 1) := mem_stage_mono (by omega) hc_acc.2
    have hp_self : p ∈ stage {{3, 5, 7, 11}} p := by
      have h1 := mem_stage_of_distinct_prime_sum_thm {{3, 5, 7, 11}} (p - 1) a b c p
        ha_pm1 hb_pm1 hc_pm1 (by omega) (by omega) (by omega) hp hsum.symm
      have heq : p - 1 + 1 = p := by omega
      rw [heq] at h1
      exact h1
    have hacc' : ∀ y ∈ p :: acc,
        y ∈ stage {{3, 5, 7, 11}} (k + 1) ∧ y ∈ stage {{3, 5, 7, 11}} y := by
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

/-- Every element of `smallMembers` lies in `stage {{3, 5, 7, 11}} k` for all `k ≥ 69` and in `stage {{3, 5, 7, 11}} x`. -/
theorem smallMembers_in_stage (k : ℕ) (hk : 69 ≤ k) :
    ∀ x ∈ smallMembers, x ∈ stage {{3, 5, 7, 11}} k ∧ x ∈ stage {{3, 5, 7, 11}} x := by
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
      prev ∈ stage {{3, 5, 7, 11}} k →
      prev + 22 ≤ n → n ≤ 40000 →
      ∃ c : ℕ, 367 ≤ c ∧ c % 2 = 1 ∧
        c ∈ stage {{3, 5, 7, 11}} (k + ls.length) ∧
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
      have ha_st : a ∈ stage {{3, 5, 7, 11}} k :=
        (smallMembers_in_stage k hk a ha_mem).1
      have hb_st : b ∈ stage {{3, 5, 7, 11}} k :=
        (smallMembers_in_stage k hk b hb_mem).1
      have hc_st : c ∈ stage {{3, 5, 7, 11}} (k + 1) :=
        mem_stage_of_distinct_prime_sum_thm {{3, 5, 7, 11}} k a b prev c ha_st hb_st hmem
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
      p ∈ stage {{3, 5, 7, 11}} p ∧ p ∈ stage {{3, 5, 7, 11}} M := by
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
    have h367_st : 367 ∈ stage {{3, 5, 7, 11}} k0 := (smallMembers_in_stage k0 (by omega) 367 h367_mem).1
    obtain ⟨c, hc367, hcodd, hc_st, hclo, hchi⟩ :=
      checkLadderFrom_cover ladderTail 367 k0 p ladderTail_ok
        (by omega) (Nat.le_refl 367) (by decide) h367_st (by omega) hle
    have hc_k1 : c ∈ stage {{3, 5, 7, 11}} k1 := by
      have hle_k : k0 + ladderTail.length ≤ k1 := by
        rw [ladderTail_len]
        omega
      exact mem_stage_mono hle_k hc_st
    have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left h2
    obtain ⟨a, b, ha_mem, hb_mem, hab, hb359, hab_sum⟩ :=
      even_pair_sum_22_672 (p - c) (by omega) (by omega) (by omega)
    have ha_k1 : a ∈ stage {{3, 5, 7, 11}} k1 := (smallMembers_in_stage k1 (by omega) a ha_mem).1
    have hb_k1 : b ∈ stage {{3, 5, 7, 11}} k1 := (smallMembers_in_stage k1 (by omega) b hb_mem).1
    have hp_k1_succ : p ∈ stage {{3, 5, 7, 11}} (k1 + 1) :=
      mem_stage_of_distinct_prime_sum_thm {{3, 5, 7, 11}} k1 a b c p ha_k1 hb_k1 hc_k1
        (by omega) (by omega) (by omega) hp (by omega)
    exact ⟨mem_stage_mono (by omega) hp_k1_succ,
      mem_stage_mono (by omega) hp_k1_succ⟩

/-- Unconditional base coverage through `40000`: every prime `p ≤ 40000` outside `{{2, 13, 17}}` enters both `stage {{3, 5, 7, 11}} p` and `stage {{3, 5, 7, 11}} 40000`. -/
theorem base_40000_complete_thm :
    ∀ p : ℕ, p ≤ 40000 → Nat.Prime p → p ≠ 2 → p ≠ 13 → p ≠ 17 →
      p ∈ stage {{3, 5, 7, 11}} p ∧ p ∈ stage {{3, 5, 7, 11}} 40000 := by
  exact base_40000_complete_aux 69 130 40000 rfl rfl rfl

end Erdos471

end
"""


def render_unit_classes_663(reps663) -> str:
    rep_items = [str(x) for x in reps663]
    rep_defs, rep_names = format_chunks(rep_items, CHUNK_SIZE, 10, "reps663Chunk", "ℕ")
    rep_list = ", ".join(rep_names)

    return f"""module

public import Erdos471.Base40000

/-!
# Coverage of All 384 Unit Residue Classes Modulo `663`

Generated deterministically by `scripts/gen_tables.py`. Exhibits for every unit residue
`r < 663` (`Nat.Coprime r 663`) a prime `a` with `3 < a ≤ 19000`, `a % 663 = r`, and
`a ∈ stage {{3, 5, 7, 11}} a`. The 663-entry table is stored in shallow chunks of at most 40
entries so elaboration and kernel reduction stay well below default recursion limits.
-/

@[expose] public section

namespace Erdos471

{rep_defs}

/-- Shallow chunked table of length `663` storing the smallest prime in `(3, 19000]` for each unit residue modulo `663` (and `0` for non-units). -/
def reps663Chunks : List (List ℕ) := [{rep_list}]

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

/-- Every unit residue class modulo `663` has a prime representative `a ∈ (3, 19000]` lying in `stage {{3, 5, 7, 11}} a`. -/
theorem unit_classes_663_thm :
    ∀ r : ℕ, r < 663 → Nat.Coprime r 663 →
      ∃ a : ℕ, 3 < a ∧ a ≤ 19000 ∧ Nat.Prime a ∧ a % 663 = r ∧
        a ∈ stage {{3, 5, 7, 11}} a := by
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
  have hstage : a ∈ stage {{3, 5, 7, 11}} a :=
    (base_40000_complete_thm a (by omega) hap ha2 ha13 ha17).1
  exact ⟨a, ha3, ha19000, hap, hamod', hstage⟩

end Erdos471

end
"""


def main():
    check_mode = "--check" in sys.argv
    small_table, even_pairs, ladder_tail, reps663 = build_tables()
    targets = {
        ROOT / "Erdos471" / "Base40000.lean": render_base40000(small_table, even_pairs, ladder_tail),
        ROOT / "Erdos471" / "UnitClasses663.lean": render_unit_classes_663(reps663),
    }
    if check_mode:
        for path, expected in targets.items():
            actual = path.read_text(encoding="utf-8")
            if actual != expected:
                raise SystemExit(f"FAIL: {path.relative_to(ROOT)} differs from scripts/gen_tables.py output")
        print("PASS: Erdos471/Base40000.lean and Erdos471/UnitClasses663.lean match scripts/gen_tables.py byte-for-byte")
    else:
        for path, content in targets.items():
            path.write_text(content, encoding="utf-8")
            print(f"WROTE {path.relative_to(ROOT)} ({len(content.splitlines())} lines)")


if __name__ == "__main__":
    main()
