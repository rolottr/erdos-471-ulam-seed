# Erdős Problem #471 — Ulam's seed and the 28-class prime ladder

**Version 0.4.0 · preliminary computational verification.** The 14 Lean statements and their proofs are unchanged from v0.3.0. The fixed-seed conclusion still depends on four explicit inputs. The [public verification runs](https://github.com/rolottr/erdos-471-ulam-seed/actions/workflows/verify-proth-ladder.yml) show the status of each class and the final Lean check.

[Erdős Problem #471](https://www.erdosproblems.com/471) defines, from a finite set of primes $Q = Q_0$, the iterated sequence $Q_{i+1} = \mathrm{step}(Q_i)$ retaining $Q_i$ and adjoining every prime equal to a sum of three pairwise distinct elements of $Q_i$. The general existential question (`Erdos471.erdos_471`) is known to follow from Vinogradov's three-prime theorem (as noted by Mrazović, Kovač, and Alon). The specific seed question for Ulam's seed $Q_0 = \{3, 5, 7, 11\}$, stated as `Erdos471.erdos_471.variants.ulam_seed` in [`FormalConjectures/ErdosProblems/471.lean`](https://github.com/google-deepmind/formal-conjectures/blob/e688457d92e4b8e29c5b1d9929df72c01d00191a/FormalConjectures/ErdosProblems/471.lean) (commit `e688457d92e4b8e29c5b1d9929df72c01d00191a`), asks whether
$$
\forall B \in \mathbb{N},\quad \exists i \in \mathbb{N},\quad B < |Q_i|.
$$

## Reproduce the ladder

The [23 December 2026 review of fr43yj](https://erdosproblemaday.com/submission/fr43yj) reported the following limitation.

> The full ladder (7,041,767,591 rungs, about 14 core-hours) was not regenerated, and the checkpoints alone do not certify it.

**27 December 2026 reproduction.** All **28 of 28** classes were regenerated from scratch. Every summary row and all 7,084 checkpoint rows matched v0.3.0 byte for byte, including all 7,056 noninitial block digests. The [run index](proth_ladder/reproduction.tsv) records class IDs, residues, elapsed nanoseconds, counts, final digests and audit chain tips. The run took 55 minutes 2.779 seconds with 12 CPU cores on Linux (GCC 13.3). Individual classes took 15.5 to 21.9 minutes. GitHub-hosted timings remain unmeasured.

Python independently replayed all 7,056 short windows (903,168 steps) and four complete million-rung blocks. The original Python checker covered residues 37 and 4 starting at indices 9,000,000 and 45,000,000 with seed 471. The new checker covered residues 25 and 11 starting at 63,000,000 and 40,000,000 with seed 47104.

The default [portable C++20 generator](proth_ladder/regenerate.cpp) starts each class at the lower boundary and searches through the first crossing of $10^{27}$. It takes no expected hashes or checkpoints as input in this mode. It checks every Proth congruence, class and gap. The [matrix workflow](.github/workflows/verify-proth-ladder.yml) compares every output byte with the committed data, including the original SHA-256 prefix and segment digests, then rebuilds Lean and runs the Python checks.

An [independent C++20 verifier](scripts/proth_accel.cpp) also replayed **all 7,041,767,591 rungs**. It regenerated rung zero in each class and replayed all 7,056 segments from the saved states. Both implementations matched the same checkpoint witnesses, prefix states, block hashes, gap extrema and **28/28 final SHA-256 digests** bit for bit. The [recorded replay](proth_ladder/accelerated-replay.txt) predates the per-class verifier option.

From the root, use GCC or Clang with C++20 and unsigned 128-bit integer support. The following commands build the default generator, check one complete block, then run the independent full replay with six threads.

```sh
make
./regenerate --class-id 0 --dir proth_ladder/checkpoints --segment 150000000
make replay THREADS=6
```

Each of the 28 CI jobs runs both programs in parallel and requires both to succeed. The optional verifier selects AVX-512 IFMA and SHA-NI at build time when available and uses portable arithmetic and SHA-256 otherwise. See the [verification guide](proth_ladder/README.md) for a single shard, forced portable replay and full regeneration.

To check the commitments, all saved witnesses and 100 pseudorandom short windows using only Python 3.8+ from the repository root, run

```sh
python3 -O scripts/spot_check_reviewer.py --samples 100
```

For a complete million-rung block, run `python3 scripts/spot_check_reviewer.py --segment 0 1000000` with a C++20 compiler. On the reproduction host the 100-window check with artifact comparison took 1.321 seconds. The complete block, including compilation, took 4.536 seconds. The [verification guide](proth_ladder/README.md) explains how to replay all 28 classes from scratch. A sample or a matching manifest alone cannot establish the intervening primality tests.

## Two proofs of unbounded growth

The [paper](paper/main.pdf) proves the stronger statement that each prime $p$ outside $\{2,13,17\}$ belongs to $Q_p$. Both proofs use the same finite base and induction. The new proof in Sections 2, 8 and 9 bypasses all of this paper's circle-method estimates. The elementary [Proth ladder](proth_ladder/) covers the entire middle interval. The upper range still uses Helfgott's published circle-method result. Sections 2–7 retain the independent direct proof.

[ProthCover.lean](Erdos471/ProthCover.lean) proves **`Erdos471.erdos_471_ulam_seed_from_proth_ladder_28`** with four explicit inputs. The published results and the ladder computation supply these inputs outside Lean.

| Input | Evidence |
|---|---|
| `h_goldbach_min` | For even $34<d\le D=4\cdot10^{18}$, take a Goldbach pair with smaller prime at most $9781$ when $d\ge20000$. See [Oliveira e Silva, Herzog and Pardi (2014), Table 4](https://doi.org/10.1090/S0025-5718-2013-02787-1). |
| `h_ap_221` | For primes $D<N\le X=415\cdot10^{18}$, [Bennett, Martin, O’Bryant and Rechnitzer (2018), Theorem 1.2](https://arxiv.org/abs/1802.00085) yields the progression prime used in Section 8. |
| `h_proth_ladder` | For every integer $X<N<10^{27}$, each of 12 classes modulo 39 and 16 modulo 51 has a prime $a$ with $20000<N-a\le D$. See [Section 9](paper/main.pdf#page=39) and the [28 summaries](proth_ladder/summary.tsv). |
| `h_helfgott_count` | For odd $N\ge10^{27}$, [Helfgott, arXiv:1501.05438v2, §14.4](https://arxiv.org/pdf/1501.05438v2#page=286) implies more than $9N$ ordered odd-prime triples as shown in Section 8. |

The original computation recorded **7,041,767,591 Proth primes** with **zero exceptions**. The largest gap was **3,999,999,662,349,090,816**, below $D-20000$. The [checkpoint checker](proth_ladder/verify_checkpoints.py) validates 7,084 saved witnesses. The [shard manifests](proth_ladder/manifests/) also commit to a separate short replay in each of 7,056 segments.

## Scope of the Lean formalization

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

    This closure theorem proves the same upstream target using the two reductions in [HelfgottBridge.lean](Erdos471/HelfgottBridge.lean). It needs a direct ternary representation only in the **6.38-decade open window $(4.15\cdot10^{20},10^{27})$**.

| Explicit input | Required range and conclusion | External basis |
|---|---|---|
| `h_goldbach` | Every even $34<d<D=4\cdot10^{18}$ is a sum of two primes. | Oliveira e Silva–Herzog–Pardi (2014) |
| `h_ap_221` | For primes $D<N\le415\cdot10^{18}$, a prime $a$ satisfies the interval and congruence above. | Consequence of [Bennett–Martin–O’Bryant–Rechnitzer (2018), Theorem 1.2](https://arxiv.org/abs/1802.00085) |
| `h_mid_window` | Each prime $415\cdot10^{18}<N<10^{27}$ has a pairwise distinct prime triple outside $\{2,13,17\}$ summing to $N$. | Bounded circle-method argument and interval verification |
| `h_helfgott_count` | For every odd $N\ge10^{27}$, the ordered odd-prime count exceeds $9N$. | Consequence of [Helfgott (2015), §14.4, after (14.51)](https://arxiv.org/pdf/1501.05438v2#page=286) |

11. **Prime ladders** (`Erdos471.proth_rung_step_mod_39`, `Erdos471.proth_rung_step_mod_51`, `Erdos471.erdos_471_ulam_seed_from_proth_ladder_28`)

    Each residue rule excludes 13 and 17 as small summands. The bound $9781$ forces distinct Goldbach summands when $N-a>20000$. The closure theorem combines these steps with the other inputs above.

### Direct proof and external estimates

The [paper](paper/main.pdf) ([source](paper/main.tex)) gives a direct circle-method argument for every prime $N>D$. Section 8 supplies independent bounds on the outer ranges. Bennett–Martin–O’Bryant–Rechnitzer (BMOR) and bounded Goldbach also cover $D<N\le4.15\cdot10^{20}$, and Helfgott's weighted estimate also covers $N\ge10^{27}$. Section 9 supplies the remaining triples for the independent proof.

The analytic estimates and the external numerical results remain outside Lean. The paper bounds the number of bad triples by $8N$, while Lean uses the sufficient bound $9N$. Helfgott's estimate gives more than $6.16\cdot10^{17}N$ triples, enough for either bound.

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
| `Challenge.lean` | Mathlib-only specification: verbatim `Erdos471.step`, `Erdos471.stage`, and `Erdos471.oddPrimeTriples` plus the fourteen headline theorems (`sorry`) |
| `Solution.lean` | Declares all fourteen headline theorems in `namespace Erdos471`, proved from the backing `*_thm` declarations |
| `Erdos471.lean` | Root library aggregator |
| `Erdos471/Defs.lean` | Verbatim `step`, `stage`, stage-1 exactness, monotonicity, triple-sum step, and exclusion of `{2, 13, 17}` |
| `Erdos471/Primality.lean` | Sound and complete computable trial-division primality checker `isPrimeSmall` up to `40000` |
| `Erdos471/Base40000.lean` | Deterministic witness tables and proof of `base_40000_complete_thm` |
| `Erdos471/UnitClasses663.lean` | Deterministic 663-entry table and proof of `unit_classes_663_thm` |
| `Erdos471/CRTReduction.lean` | Exact algebraic CRT reduction (`443 * p mod 663`, all five exclusion cases) and `crt_goldbach_reduction_thm` |
| `Erdos471/UlamSeed.lean` | Strong induction + Euclid's infinitude of primes yielding `erdos_471_ulam_seed_conditional_thm` |
| `Erdos471/HelfgottBridge.lean` | Odd-prime counting, mod-221 reduction, and four-input conditional closure |
| `Erdos471/ProthCover.lean` | Modulo 39 and 51 steps and closure from the 28 prime windows |
| `proth_ladder/` | Original C generator and Python checker, summaries, checkpoints, C++20 regenerator and manifests |
| `scripts/spot_check_reviewer.py` | Python witness, digest and chain checks, independent replay and artifact aggregation |
| `scripts/gen_tables.py` | Deterministic generator and `--check` verifier for `Base40000.lean` and `UnitClasses663.lean` |
| `scripts/check_statements.py` | Definition/statement identity check (`Challenge` == `Solution` == backing) with eight negative controls |
| `scripts/check_axioms.lean` | Kernel-checked `private example` type checks and `#print axioms` for all fourteen public theorems |
| `scripts/lean_gate.py`, `scripts/lean/GateAudit.lean`, `scripts/leanlex.py` | Source scan, `leanchecker` kernel replay, and out-of-band axiom audit |
| `comparator.json`, `formalization.yaml`, `verify.sh` | Palomar comparator configuration, metadata, and one-command local verification |

## Verification

Check the saved prime witnesses, the paper's finite arithmetic and the 48-mutation self-test separately from the Lean suite.

```bash
python3 -O proth_ladder/verify_checkpoints.py
python3 -O scripts/verify_471.py
python3 -O scripts/verify_471.py --self-test
```

The [verifier](scripts/verify_471.py) checks the finite witnesses and selected numerical estimates with outward rounding. Its normal run ends with `FINITE_ONLY`. Its self-test ends with `PLANTS_CAUGHT` after rejecting all 48 mutations and rerunning the clean checks. These checks do not prove the analytic reductions or reproduce the external computations.

Run the Lean verification suite:

```bash
bash verify.sh
```

This checks:
1. Byte-for-byte regeneration of `Erdos471/Base40000.lean` and `Erdos471/UnitClasses663.lean` via `scripts/gen_tables.py --check`.
2. Definition and statement identity between `Challenge.lean`, `Solution.lean`, and `Erdos471/*.lean` (including eight negative controls) via `scripts/check_statements.py`.
3. Clean elaboration of `Challenge.lean` with `#guard_msgs` requiring the expected `sorry` warning at each of the fourteen statement holes and rejecting other diagnostics.
4. Sequential `lake build` of all `Erdos471.*` modules, `Erdos471`, and `Solution`.
5. Kernel type-check and `#print axioms` report via `lake env lean scripts/check_axioms.lean`.
6. Full mechanical gate (`scripts/lean_gate.py`): heuristic source scan, pinned `lake-manifest.json` check, `leanchecker` kernel replay of all local modules, and out-of-band axiom audit of all 66 audited declarations.

To also run the Palomar Comparator locally against the built `Challenge` and `Solution` modules:

```bash
lake comparator --config comparator.json
```

GitHub Actions CI (`.github/workflows/verify.yml`) runs `bash verify.sh` on every push, tag, and pull request. A push to `main` also runs Palomar's advisory mechanical preflight (`.github/workflows/palomar-preflight.yml`).

## Prior work and scope

The original [v0.3.0 computation](https://github.com/rolottr/erdos-471-ulam-seed/tree/820939554ddb7dfa7fc25964deaabd519e7e3eb3/proth_ladder) and [Section 9](paper/main.pdf#page=39) supply the reference ladder and argument. The [formal-conjectures status proposal](https://github.com/google-deepmind/formal-conjectures/pull/11193) cites the same work. This update concerns reproducibility of the fixed-seed computation, as of 27 December 2026. It makes no claim of external acceptance. The three published inputs remain external to the Lean proof.

## AI involvement

AI agents assisted with the original proof and Lean development under the author's supervision, as described in [formalization.yaml](formalization.yaml). Codex wrote the portable C++20 generator, Python replay tools and matrix workflow. Gemini independently wrote the second C++20 verifier. Codex integrated its per-shard mode and build configuration. The programs share the ladder specification, record format and v0.3.0 reference data.

## Attribution and License

Licensed under the Apache License, Version 2.0 ([`LICENSE`](LICENSE)). `Erdos471.step` and `Erdos471.stage` replicate [`FormalConjectures/ErdosProblems/471.lean`](https://github.com/google-deepmind/formal-conjectures/blob/e688457d92e4b8e29c5b1d9929df72c01d00191a/FormalConjectures/ErdosProblems/471.lean) (Apache-2.0); see [`NOTICE`](NOTICE) for full third-party attribution.
