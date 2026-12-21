# Erdős Problem #471 — Ulam's Seed Base Coverage, CRT Reduction, and Conditional Closure

**Version 0.1.0** (Lean 4 and Mathlib `v4.37.0`, Lean's module system; all eight headline theorems are stated in [`Challenge.lean`](Challenge.lean) and proved in [`Solution.lean`](Solution.lean) for Palomar registry comparison).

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

### Proved conditionally in Lean 4 (explicit hypotheses, no axioms)

7. **Conditional closure of Ulam's seed (`Erdos471.erdos_471_ulam_seed_conditional`):**
   Proves the exact upstream target statement
   ```lean
   ∀ B : ℕ, ∃ i : ℕ, B < (stage {3, 5, 7, 11} i).card
   ```
   given two **explicit theorem parameters** (never postulated as axioms):
   - `h_goldbach`: every even integer $21{,}000 < d < 4 \cdot 10^{18}$ is a sum of two primes;
   - `h_ternary`: every prime $N > 4 \cdot 10^{18}$ is a sum of three pairwise distinct primes outside $\{2, 13, 17\}$.

### External mathematical boundary (not formalized in Lean here)

Neither `h_goldbach` nor `h_ternary` is proved inside Lean 4 in this repository. In the accompanying analytic proof (and outward-interval verifier `verify_471.py`), those two statements rest on five published external results:

1. **T. Oliveira e Silva, S. Herzog, and S. Pardi**, *Empirical verification of the even Goldbach conjecture and computation of prime gaps up to $4 \cdot 10^{18}$*, Math. Comp. 83 (2014), 2033–2060 (supplying `h_goldbach` on $21{,}000 < d < 4 \cdot 10^{18}$).
2. **D. Platt and T. Trudgian**, *The Riemann hypothesis is true up to $3 \cdot 10^{12}$*, Bull. Lond. Math. Soc. 53 (2021), 792–797 (Theorem 1).
3. **D. J. Platt**, *Numerical computations concerning the GRH*, Math. Comp. 85 (2016), 3009–3027 (Theorem 7.1 for conductors $d \le 400{,}000$).
4. **O. Ramaré**, *On Šnirel'man's constant*, Ann. Scuola Norm. Sup. Pisa Cl. Sci. (4) 22 (1995), 645–706 (Lemma 3.5(1)).
5. **H. L. Montgomery and R. C. Vaughan**, *The large sieve*, Mathematika 20 (1973), 119–134 (Lemma 7, (4.3)).

## Repository Layout

| Path | Role |
|---|---|
| `Challenge.lean` | Mathlib-only specification: verbatim `Erdos471.step` and `Erdos471.stage` plus the eight headline theorems (`sorry`) |
| `Solution.lean` | Declares all eight headline theorems in `namespace Erdos471`, proved from the backing `*_thm` declarations |
| `Erdos471.lean` | Root library aggregator |
| `Erdos471/Defs.lean` | Verbatim `step`, `stage`, stage-1 exactness, monotonicity, triple-sum step, and exclusion of `{2, 13, 17}` |
| `Erdos471/Primality.lean` | Sound and complete computable trial-division primality checker `isPrimeSmall` up to `40000` |
| `Erdos471/Base40000.lean` | Deterministic witness tables and proof of `base_40000_complete_thm` |
| `Erdos471/UnitClasses663.lean` | Deterministic 663-entry table and proof of `unit_classes_663_thm` |
| `Erdos471/CRTReduction.lean` | Exact algebraic CRT reduction (`443 * p mod 663`, all five exclusion cases) and `crt_goldbach_reduction_thm` |
| `Erdos471/UlamSeed.lean` | Strong induction + Euclid's infinitude of primes yielding `erdos_471_ulam_seed_conditional_thm` |
| `scripts/gen_tables.py` | Deterministic generator and `--check` verifier for `Base40000.lean` and `UnitClasses663.lean` |
| `scripts/check_statements.py` | Definition/statement identity check (`Challenge` == `Solution` == backing) with four negative controls |
| `scripts/check_axioms.lean` | Kernel-checked `private example` type checks and `#print axioms` for all eight public theorems |
| `scripts/lean_gate.py`, `scripts/lean/GateAudit.lean`, `scripts/leanlex.py` | Source scan, `leanchecker` kernel replay, and out-of-band axiom audit |
| `comparator.json`, `formalization.yaml`, `verify.sh` | Palomar comparator configuration, metadata, and one-command local verification |

## Verification

Run the complete local verification suite:

```bash
bash verify.sh
```

This checks:
1. Byte-for-byte regeneration of `Erdos471/Base40000.lean` and `Erdos471/UnitClasses663.lean` via `scripts/gen_tables.py --check`.
2. Definition and statement identity between `Challenge.lean`, `Solution.lean`, and `Erdos471/*.lean` (including four negative controls) via `scripts/check_statements.py`.
3. Clean elaboration of `Challenge.lean` with exactly eight `sorry` warnings and no other diagnostics.
4. Single-threaded sequential `lake build` of all `Erdos471.*` modules, `Erdos471`, and `Solution`.
5. Kernel type-check and `#print axioms` report via `lake env lean scripts/check_axioms.lean`.
6. Full mechanical gate (`scripts/lean_gate.py`): heuristic source scan, pinned `lake-manifest.json` check, `leanchecker` kernel replay of all local modules, and out-of-band axiom audit of all 54 declarations.

To also run the Palomar Comparator locally against the built `Challenge` and `Solution` modules:

```bash
lake comparator --config comparator.json
```

GitHub Actions CI (`.github/workflows/verify.yml`) runs `bash verify.sh` on every push, tag, and pull request. A push to `main` also runs Palomar's advisory mechanical preflight (`.github/workflows/palomar-preflight.yml`).

## Attribution and License

Licensed under the Apache License, Version 2.0 ([`LICENSE`](LICENSE)). `Erdos471.step` and `Erdos471.stage` replicate [`FormalConjectures/ErdosProblems/471.lean`](https://github.com/google-deepmind/formal-conjectures/blob/e688457d92e4b8e29c5b1d9929df72c01d00191a/FormalConjectures/ErdosProblems/471.lean) (Apache-2.0); see [`NOTICE`](NOTICE) for full third-party attribution.
