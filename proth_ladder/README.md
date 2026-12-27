# Proth prime ladders for Erdős #471

The [class summaries](summary.tsv) record **7,041,767,591 proved prime rungs** in 28 classes, zero exceptions and a maximum gap of 3,999,999,662,349,090,816. [Section 9](../paper/main.pdf#page=39) proves the middle-range implication. The Lean theorem `Erdos471.erdos_471_ulam_seed_from_proth_ladder_28` takes the resulting prime windows as an explicit hypothesis.

## Full C++20 regeneration

Run from `proth_ladder/` on Linux with GCC or Clang supporting unsigned 128-bit integers. This implementation uses only the standard library. The [matrix](../.github/workflows/verify-proth-ladder.yml) runs one job per zero-based index in [residues.inc](residues.inc). For example, ID 0 means residue 1 modulo 51. A full single-class run reads no saved rungs, hashes or stopping indices.

```bash
set -euo pipefail
g++ -O3 -std=c++20 -Wall -Wextra -Werror regenerate.cpp -o regenerate
./regenerate --self-test
mkdir results
for id in {0..27}; do
  ./regenerate --class-id "$id" --dir results
  cmp results/shard_"$id".sha256 manifests/shard_"$id".sha256
  (cd results && sha256sum --strict -c ../manifests/shard_"$id".sha256)
done
python3 -O verify_checkpoints.py
python3 -O ../scripts/spot_check_reviewer.py --results results --samples 100 --python-segments 2
```

For just one class, substitute `for id in 0; do` and omit the final aggregation command. For only the complete first block, use `./regenerate --class-id 0 --dir checkpoints --segment 0`. Segment mode takes its start witness and end index from the checkpoint file and checks the regenerated end witness and block digest. Full mode checks every transition, including the first crossing of $10^{27}$, and emits every prefix state and digest.

The [reviewer script](../scripts/spot_check_reviewer.py) pins the original v0.3.0 summary, all checkpoint bytes in class order, the original checker, the residue list, and the Lean files defining the interface. It checks each checkpoint and both ends of each short window using Python's three-argument `pow`. Given `--results`, it compares the complete set of 112 outputs byte for byte. `--samples 100 --seed 471` independently regenerates 100 short windows. Choose another seed to change the selection, or `--samples 7056` for all windows. `--python-segments 2` uses the same sampling scheme for two whole blocks, which can take several minutes. Only full regeneration checks all intermediate rungs. For a negative control, `--fault` replaces a valid witness with 2 and must report `VIOLATION:` with status 10. Run `--self-test` to check the fault and restored control together.

## Independent full replay

Run from the **repository root**. The first command builds the portable generator. The second builds the independent verifier, runs its self-test and checks all 28 classes. Adjust the thread count for the available CPUs.

```sh
make
make replay THREADS=6
```

For one class or a short comparison of the two implementations, use the following commands. The benchmark checks one million-rung segment starting at index 150,000,000 in each of residues 1 and 2. It omits the final summary check. The class command checks the entire first residue, including its summary.

```sh
make regenerate proth_accel
./regenerate --class-id 0 --dir proth_ladder/checkpoints --segment 150000000
./proth_accel --bench proth_ladder/checkpoints 1 1
./proth_accel --verify-class proth_ladder 1 0
```

The [Makefile](../Makefile) probes the compiler's native CPU macros for AVX-512 F, DQ and IFMA, SHA and SSSE3. On a match it enables those extensions for the second binary only. Otherwise the verifier uses scalar Montgomery arithmetic and portable SHA-256. Build on the machine that runs the verifier. Use `make replay NATIVE=0 THREADS=6` to force a generic build. Neither C++20 program needs OpenSSL.

The verifier uses 32 lanes and a sieve limit of 768. It regenerates the first witness and its hash state, then checks every subsequent transition in parallel segments. Each segment must reproduce the next witness, running digest, unpadded state and block digest. Each class must also match both gap extrema, endpoints, count, zero exceptions and final SHA-256. The generator independently produces the same checkpoints from scratch. The [recorded replay](accelerated-replay.txt) covers all 7,041,767,591 rungs. Agreement is measured by these commitments, without storing seven billion individual records.

### Why the arithmetic suffices

For every accepted $p=k2^m+1$, the odd coefficient satisfies $0<k<2^m$ and the witness satisfies $a^{(p-1)/2}=-1$ modulo $p$. For each prime divisor $q$ of $p$, the order of $a$ modulo $q$ divides $k2^m$ but does not divide $k2^{m-1}$. Thus $2^m$ divides $q-1$ and $q>\sqrt p$, proving primality. Trial division and quadratic reciprocity in [proth.hpp](proth.hpp) only guide the search. Every returned candidate must pass the exponentiation and all range, shape, residue and gap checks.

The portable generator’s square routine uses radix $R=2^{128}$ and cancels two base-$2^{64}$ limbs. Since $2^{35}$ divides $p-1$, $(p-2)p$ is $-1$ modulo $2^{64}$. The square input is below $398p$ even immediately after multiplication by a base. Thus its square divided by $R$ is below $p$ for $p<2^{90}$. Adding the Montgomery correction gives a result below $2p$. The last operation is a square, so the two representatives checked for $-R$ suffice. Python instead uses exact modular powers and tries prime bases in increasing order.

### Manifest and chain encoding

Each `manifests/shard_ID.sha256` is a standard SHA-256 checksum file for the checkpoint TSV, the single summary line (with LF), and the accompanying audit TSV. Full regeneration reproduces those three files and the checksum file. The original summary and checkpoint formats below are unchanged.

For every new segment, let $i$ and $p$ be the preceding checkpoint index and prime. Put $n=\min(10^6,\lceil(10^{27}-p)/\mathrm{STEP}\rceil)$ and $w=\min(128,n)$. At least $n$ steps remain through the next checkpoint. Interpret the first 16 hex digits of the preceding prefix SHA-256 as an integer $u$. Sample the steps after $L=i+(u\bmod(n-w+1))$ through $L+w$. The first and last witnesses and SHA-256 of those $w$ records form the audit payload. It is deterministic and can be verified independently by searching forward from the recorded start. The full run binds the slice to its actual position.

Each audit row contains the end checkpoint index, a chain digest, and the payload, separated by tabs. The payload fields are `L p m k a L+w p m k a block_sha256` separated by tabs. At index zero the row ends after the digest and the payload is empty. Beginning with 64 ASCII zeroes, compute the next digest as the lowercase SHA-256 hex of the preceding hex digest, LF, the original checkpoint line including LF, the payload and LF. There are no spaces or carriage returns. The checkpoint row itself includes the SHA-256 of the entire intervening block. A new audit digest alone cannot authenticate a block without replay.

## Original v0.3.0 checker and C99 generator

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
