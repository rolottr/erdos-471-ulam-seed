# Erdős Problem #471 — Ulam's Seed Base Coverage, CRT Reduction, and Conditional Closure

**Version 0.2.0** (Lean 4 and Mathlib `v4.37.0`, Lean's module system; all eleven headline theorems are stated in [`Challenge.lean`](Challenge.lean) and proved in [`Solution.lean`](Solution.lean) for Palomar registry comparison).

[Erdős Problem #471](https://www.erdosproblems.com/471) defines, from a finite set of primes $Q = Q_0$, the iterated sequence $Q_{i+1} = \mathrm{step}(Q_i)$ retaining $Q_i$ and adjoining every prime equal to a sum of three pairwise distinct elements of $Q_i$. The general existential question (`Erdos471.erdos_471`) is known to follow from Vinogradov's three-prime theorem (as noted by Mrazović, Kovač, and Alon). The specific seed question for Ulam's seed $Q_0 = \{3, 5, 7, 11\}$, stated as `Erdos471.erdos_471.variants.ulam_seed` in [`FormalConjectures/ErdosProblems/471.lean`](https://github.com/google-deepmind/formal-conjectures/blob/e688457d92e4b8e29c5b1d9929df72c01d00191a/FormalConjectures/ErdosProblems/471.lean) (commit `e688457d92e4b8e29c5b1d9929df72c01d00191a`), asks whether
$$
\forall B \in \mathbb{N},\quad \exists i \in \mathbb{N},\quad B < |Q_i|.
$$

## Honest Scope: What Lean 4 Proves Unconditionally vs. Conditionally

All proofs in [`Solution.lean`](Solution.lean) and [`Erdos471/`](Erdos471/) compile in Lean 4 `v4.37.0` with **zero `sorry`**, **zero `admit`**, **zero `native_decide`**, and **standard axioms only** (`propext`, `Classical.choice`, `Quot.sound`).

### Proved unconditionally in Lean 4

1. **Exact stage 1 (`Erdos471.stage_one_exact`):**
   `stage {3, 5, 7, 11} 1 = {3, 5, 7, 11, 19, 23}` (matching `ulam_seed_first_stage` upstream).
2. **Exact forbidden-prime exclusion (`Erdos471.excluded_primes`):**
   For every $i \in \mathbb{N}$, $2 \notin Q_i$, $13 \notin Q_i$, and $17 \notin Q_i$.
3. **Stage monotonicity and admission (`Erdos471.stage_monotone`, `Erdos471.mem_stage_of_distinct_prime_sum`):**
   $i \le j \implies \mathrm{stage}\,Q\,i \subseteq \mathrm{stage}\,Q\,j$, and any prime $p = a + b + c$ with pairwise distinct $a, b, c \in \mathrm{stage}\,Q\,i$ enters $\mathrm{stage}\,Q\,(i + 1)$.
4. **Complete finite base through $40{,}000$ (`Erdos471.base_40000_complete`):**
   Every prime $p \le 40{,}000$ with $p \notin \{2, 13, 17\}$ satisfies both $p \in \mathrm{stage}\,\{3, 5, 7, 11\}\,p$ and $p \in \mathrm{stage}\,\{3, 5, 7, 11\}\,40000$. Rather than enumerating all $4{,}196$ non-seed primes individually, [`Erdos471/Base40000.lean`](Erdos471/Base40000.lean) proves this via three compact layers checked in the kernel:
   - a 69-step witness chain generating all 73 usable primes $p \le 383$ (verified complete by a sound and complete trial-division primality checker [`Erdos471/Primality.lean`](Erdos471/Primality.lean)),
   - 326 distinct-prime pair sums covering every even integer in $[22, 672]$ using primes $\le 359$, and
   - a 61-prime ladder from $367$ to $39{,}581$ with steps in $[22, 650]$ reaching stage $130$ and covering every prime $p \in [389, 40{,}000]$ in one additional step into stage $131$.
5. **All 384 unit residue classes modulo $663$ (`Erdos471.unit_classes_663`):**
   Every $r < 663$ with $\gcd(r, 663) = 1$ has a prime representative $a \in (3, 19000]$ (maximum representative $15{,}427$) with $a \equiv r \pmod{663}$ and $a \in \mathrm{stage}\,\{3, 5, 7, 11\}\,a$.
6. **Algebraic CRT reduction (`Erdos471.crt_goldbach_reduction`):**
   For **any** cutoff $D \in \mathbb{N}$, assuming bare bounded even Goldbach on $(21000, D)$ (without assuming distinctness or prime exclusions), choosing $a \equiv 443 p \pmod{663}$ forces $d = p - a \in (21000, D)$, $442 \mid d$, $3 \mid (p - 2a)$, and $p - 2a > 2000$, ruling out all five forbidden configurations ($r, s = 2$; $r, s = 13$; $r, s = 17$; $r = s$; $r, s = a$) and proving $p \in \mathrm{stage}\,\{3, 5, 7, 11\}\,p \cap \mathrm{stage}\,\{3, 5, 7, 11\}\,D$ for every prime $p \le D$ outside $\{2, 13, 17\}$.

7. **Helfgott count deduction (`Erdos471.distinct_outside_2_13_17_of_odd_triple_count`)**
   `oddPrimeTriples N` counts ordered triples of odd primes summing to $N$, allowing repetitions. Each of three equality patterns and six placements of $13$ or $17$ is determined by one free coordinate below $N$. Lean covers all bad triples by the image of a set of size $9N$. A larger count guarantees a pairwise distinct triple outside $\{2,13,17\}$.
8. **Mod-221 reduction (`Erdos471.crt_high_step_mod_221`)**
   For a prime $N>D\ge 35$, take a prime $a\equiv N\pmod{221}$ with $\max(N-D,\lfloor N/2\rfloor)<a\le N-35$. Then $d=N-a$ is even, divisible by $13$ and $17$, and satisfies $34<d<D$. Every Goldbach pair for $d$ avoids $2,13,17$ and has distinct entries. Both entries are smaller than $a$.

### Proved conditionally in Lean 4 (explicit hypotheses, no axioms)

9. **Conditional closure of Ulam's seed (`Erdos471.erdos_471_ulam_seed_conditional`):**
   Proves the exact upstream target statement
   ```lean
   ∀ B : ℕ, ∃ i : ℕ, B < (stage {3, 5, 7, 11} i).card
   ```
   given two **explicit theorem parameters** (never postulated as axioms):
   - `h_goldbach`: every even integer $21{,}000 < d < 4 \cdot 10^{18}$ is a sum of two primes;
   - `h_ternary`: every prime $N > 4 \cdot 10^{18}$ is a sum of three pairwise distinct primes outside $\{2, 13, 17\}$.

10. **Closure from four inputs (`Erdos471.erdos_471_ulam_seed_from_published_interfaces`)**

    Version 0.2.0 preserves the original eight signatures. The new closure theorem proves the same upstream target using the two reductions in [HelfgottBridge.lean](Erdos471/HelfgottBridge.lean). It needs a direct ternary representation only in the **6.38-decade open window $(4.15\cdot10^{20},10^{27})$**.

| Explicit input | Required range and conclusion | External basis |
|---|---|---|
| `h_goldbach` | Every even $34<d<D=4\cdot10^{18}$ is a sum of two primes. | Oliveira e Silva–Herzog–Pardi (2014) |
| `h_ap_221` | For primes $D<N\le415\cdot10^{18}$, a prime $a$ satisfies the interval and congruence above. | Consequence of [Bennett–Martin–O’Bryant–Rechnitzer (2018), Theorem 1.2](https://arxiv.org/abs/1802.00085) |
| `h_mid_window` | Each prime $415\cdot10^{18}<N<10^{27}$ has a pairwise distinct prime triple outside $\{2,13,17\}$ summing to $N$. | Bounded circle-method argument and interval verification |
| `h_helfgott_count` | For every odd $N\ge10^{27}$, the ordered odd-prime count exceeds $9N$. | Consequence of [Helfgott (2015), §14.4, after (14.51)](https://arxiv.org/pdf/1501.05438v2#page=286) |

### External mathematical boundary

The [paper](paper/main.pdf) ([source](paper/main.tex)) gives a direct circle-method argument for every prime $N>D$. Two ranges have **independent double coverage**. Bennett–Martin–O’Bryant–Rechnitzer (BMOR) and bounded Goldbach also cover $D<N\le4.15\cdot10^{20}$, and Helfgott's weighted estimate also covers $N\ge10^{27}$. Only the open interval between these ranges needs the direct argument in the four-input theorem.

Lean proves the implications from the four inputs. The analytic estimates and the external numerical results remain outside Lean. The paper bounds the number of bad triples by $8N$, while Lean uses the sufficient bound $9N$. Helfgott's estimate gives more than $6.16\cdot10^{17}N$ triples, enough for either bound.

For primitive conductors $1<d\le400{,}000$, the direct argument uses the **parity-independent Platt bound** $\max(10^8/d,200+37.5\cdot10^6/d)$. It uses the smaller coefficient for both parities.

Additional external references for Goldbach and the analytic argument follow.

1. **T. Oliveira e Silva, S. Herzog, and S. Pardi**, *Empirical verification of the even Goldbach conjecture and computation of prime gaps up to $4 \cdot 10^{18}$*, Math. Comp. 83 (2014), 2033–2060 (supplying `h_goldbach` on $34 < d < 4 \cdot 10^{18}$).
2. **D. Platt and T. Trudgian**, *The Riemann hypothesis is true up to $3 \cdot 10^{12}$*, Bull. Lond. Math. Soc. 53 (2021), 792–797 (Theorem 1).
3. **D. J. Platt**, *Numerical computations concerning the GRH*, Math. Comp. 85 (2016), 3009–3027 ([preprint, Theorem 7.1](https://arxiv.org/abs/1305.3087v1) and [accepted manuscript, Theorem 9.1](https://research-information.bris.ac.uk/ws/portalfiles/portal/67056136/platt_grh3.0.pdf)).
4. **O. Ramaré**, *On Šnirel'man's constant*, Ann. Scuola Norm. Sup. Pisa Cl. Sci. (4) 22 (1995), 645–706 (Lemma 3.5(1)).
5. **H. L. Montgomery and R. C. Vaughan**, *The large sieve*, Mathematika 20 (1973), 119–134 (Lemma 7, (4.3)).

## Repository Layout

| Path | Role |
|---|---|
| `Challenge.lean` | Mathlib-only specification: verbatim `Erdos471.step`, `Erdos471.stage`, and `Erdos471.oddPrimeTriples` plus the eleven headline theorems (`sorry`) |
| `Solution.lean` | Declares all eleven headline theorems in `namespace Erdos471`, proved from the backing `*_thm` declarations |
| `Erdos471.lean` | Root library aggregator |
| `Erdos471/Defs.lean` | Verbatim `step`, `stage`, stage-1 exactness, monotonicity, triple-sum step, and exclusion of `{2, 13, 17}` |
| `Erdos471/Primality.lean` | Sound and complete computable trial-division primality checker `isPrimeSmall` up to `40000` |
| `Erdos471/Base40000.lean` | Deterministic witness tables and proof of `base_40000_complete_thm` |
| `Erdos471/UnitClasses663.lean` | Deterministic 663-entry table and proof of `unit_classes_663_thm` |
| `Erdos471/CRTReduction.lean` | Exact algebraic CRT reduction (`443 * p mod 663`, all five exclusion cases) and `crt_goldbach_reduction_thm` |
| `Erdos471/UlamSeed.lean` | Strong induction + Euclid's infinitude of primes yielding `erdos_471_ulam_seed_conditional_thm` |
| `Erdos471/HelfgottBridge.lean` | Odd-prime counting, mod-221 reduction, and four-input conditional closure |
| `scripts/gen_tables.py` | Deterministic generator and `--check` verifier for `Base40000.lean` and `UnitClasses663.lean` |
| `scripts/check_statements.py` | Definition/statement identity check (`Challenge` == `Solution` == backing) with six negative controls |
| `scripts/check_axioms.lean` | Kernel-checked `private example` type checks and `#print axioms` for all eleven public theorems |
| `scripts/lean_gate.py`, `scripts/lean/GateAudit.lean`, `scripts/leanlex.py` | Source scan, `leanchecker` kernel replay, and out-of-band axiom audit |
| `comparator.json`, `formalization.yaml`, `verify.sh` | Palomar comparator configuration, metadata, and one-command local verification |

## Verification

Run the paper's finite arithmetic checks and the 48-mutation self-test separately from the Lean suite.

```bash
python3 -O scripts/verify_471.py
python3 -O scripts/verify_471.py --self-test
```

The [verifier](scripts/verify_471.py) checks the finite witnesses and selected numerical estimates with outward rounding. The first command ends with `FINITE_ONLY`. The second ends with `PLANTS_CAUGHT` after rejecting all 48 mutations and rerunning the clean checks. These checks do not prove the analytic reductions or reproduce the external computations.

Run the Lean verification suite:

```bash
bash verify.sh
```

This checks:
1. Byte-for-byte regeneration of `Erdos471/Base40000.lean` and `Erdos471/UnitClasses663.lean` via `scripts/gen_tables.py --check`.
2. Definition and statement identity between `Challenge.lean`, `Solution.lean`, and `Erdos471/*.lean` (including six negative controls) via `scripts/check_statements.py`.
3. Clean elaboration of `Challenge.lean` with `#guard_msgs` requiring the expected `sorry` warning at each of the eleven statement holes and rejecting other diagnostics.
4. Sequential `lake build` of all `Erdos471.*` modules, `Erdos471`, and `Solution`.
5. Kernel type-check and `#print axioms` report via `lake env lean scripts/check_axioms.lean`.
6. Full mechanical gate (`scripts/lean_gate.py`): heuristic source scan, pinned `lake-manifest.json` check, `leanchecker` kernel replay of all local modules, and out-of-band axiom audit of all 60 declarations.

To also run the Palomar Comparator locally against the built `Challenge` and `Solution` modules:

```bash
lake comparator --config comparator.json
```

GitHub Actions CI (`.github/workflows/verify.yml`) runs `bash verify.sh` on every push, tag, and pull request. A push to `main` also runs Palomar's advisory mechanical preflight (`.github/workflows/palomar-preflight.yml`).

## Attribution and License

Licensed under the Apache License, Version 2.0 ([`LICENSE`](LICENSE)). `Erdos471.step` and `Erdos471.stage` replicate [`FormalConjectures/ErdosProblems/471.lean`](https://github.com/google-deepmind/formal-conjectures/blob/e688457d92e4b8e29c5b1d9929df72c01d00191a/FormalConjectures/ErdosProblems/471.lean) (Apache-2.0); see [`NOTICE`](NOTICE) for full third-party attribution.
