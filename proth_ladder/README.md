# Proth prime ladders for Erdős #471

The [class summaries](summary.tsv) record **7,041,767,591 proved prime rungs** in 28 classes, zero exceptions and a maximum gap of 3,999,999,662,349,090,816. [Section 9](../paper/main.pdf#page=39) proves the middle-range implication. The Lean theorem `Erdos471.erdos_471_ulam_seed_from_proth_ladder_28` takes the resulting prime windows as an explicit hypothesis.

## Check the data

Run these commands from this directory. Python 3.8+ needs only the standard library. The C99 build requires GCC or Clang with 128-bit integer support and OpenSSL headers and libcrypto with SHA-256 context access.

```sh
python3 -O verify_checkpoints.py
cc -std=c99 -O3 -march=native -Wall -Wextra -Werror proth_ladder_471.c -lcrypto -o ladder
./ladder --self-test
./ladder --samples | python3 -O verify_checkpoints.py --samples
(cd checkpoints && ../ladder --segment 1 1000000)
```

With Homebrew OpenSSL, use this build command if the headers are outside the default search path.

```sh
cc -std=c99 -O3 -march=native -Wall -Wextra -Werror \
  -I"$(brew --prefix openssl)/include" proth_ladder_471.c \
  -L"$(brew --prefix openssl)/lib" -lcrypto -o ladder
```

Python checks the cover, summary bounds, checkpoint indices, endpoint agreement and all 7,084 saved Proth witnesses by arbitrary-precision modular exponentiation. The samples compare 1,024 C search results with an independent Python search. The segment command takes about three seconds on a recent CPU. It restores the prefix at index 1,000,000 and recomputes through index 2,000,000, comparing the entire next row including the prime, running digest, state and block digest. Start at 251000000 in class 1 to check its final crossing of $10^{27}$.

## Reproduce the full computation

Use an empty output directory. This is a multi-billion-rung calculation. Adjust the number of parallel processes to suit the available CPUs.

```sh
set -eu
mkdir results
(
  cd results
  tr -d ' ' < ../residues.inc | tr ',' '\n' | xargs -P 8 -n 1 ../ladder --run > progress.log
  cat class_*.exceptions.tsv > exceptions.tsv
  for r in $(tr ',' ' ' < ../residues.inc); do
    cmp "class_$r.checkpoints.tsv" "../checkpoints/class_$r.checkpoints.tsv"
    cat "class_$r.summary"
  done > rows.tsv
  tail -n +2 ../summary.tsv | cmp - rows.tsv
)
python3 -O verify_checkpoints.py results
```

For a second C pass with repeated witness checks against the regenerated files, run
`(cd results && tr -d ' ' < ../residues.inc | tr ',' '\n' | xargs -P 8 -n 1 ../ladder --verify-self)`.
An independent Python replay of one random block uses `python3 -O verify_checkpoints.py --segments 1 --seed 471`. Use `--full` for the much slower Python replay of every rung, prefix digest and gap statistic. Checkpoints alone cannot certify unrecorded rungs.

## Cover and search

Write $X=415\cdot10^{18}$ and $D=4\cdot10^{18}$. For a prime $X<N\le10^{27}$ the following choices give a unique class by the Chinese remainder theorem.

| Target | Rung $p$ | Modulus | Classes | Rungs |
|---|---|---:|---:|---:|
| $N\equiv1\pmod3$ | $p\equiv2\pmod3$, $p\equiv N\pmod{13}$ | 39 | 12 | 3,014,747,590 |
| $N\equiv2\pmod3$ | $p\equiv1\pmod3$, $p\equiv N\pmod{17}$ | 51 | 16 | 4,027,020,001 |

Each ladder starts in $(X-D,X-20000]$, reaches $10^{27}$ and has gaps at most $D-20000$. Taking the last rung below $N-20000$ gives $20000<N-p\le D$. In each row both $N-p-13$ and $N-p-17$ have a proper divisor among $3,13,17$.

Starting from $X-D$, search downward in each step window. In the band $4^{m-1}<p\le4^m$, enumerate $p=1+t2^m$ with the required residue. Remove factors of two from $t$ to recover the odd part $k$ and corresponding exponent $M$. A rung requires $0<k<2^M$ and a witness $b$ with $b^{(p-1)/2}\equiv-1\pmod p$. Proth's theorem proves primality. The search uses prime bases through 199 and stops with an error if no proof is found.

## File format

The header of `summary.tsv` lists the residue, first and last primes, rung count, minimum and maximum gaps, exception count and final SHA-256 digest. The residue identifies the modulus because the families differ modulo 3. Each headerless `checkpoints/class_R.checkpoints.tsv` has eight tab-separated fields in order.

1. Zero-based index, saved at zero, multiples of one million and the final index.
2. Prime $p$.
3. Exponent $M$.
4. Odd coefficient $k$.
5. Witness $b$.
6. Inclusive prefix SHA-256.
7. Eight concatenated hexadecimal SHA-256 state words before padding.
8. SHA-256 of records after the previous checkpoint through this one. The initial block contains only rung zero.

Each hash record is 64 bytes, the unsigned integers $(p,M,k,b)$ in order, each encoded in 16 little-endian bytes.
