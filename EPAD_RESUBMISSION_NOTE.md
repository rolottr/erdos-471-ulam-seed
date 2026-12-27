# Draft follow-up to fr43yj · Erdős #471, Ulam seed

The [public GitHub Actions workflow](https://github.com/rolottr/erdos-471-ulam-seed/actions/workflows/verify-proth-ladder.yml) runs two independently implemented C++20 verifiers across 28 classes. It addresses the [request for full regeneration](https://erdosproblemaday.com/submission/fr43yj) of all **7,041,767,591 rungs**. The fixed-seed conclusion remains conditional on three published results and this finite computation.

Each job runs [regenerate](proth_ladder/regenerate.cpp) from the lower boundary without checkpoint input. It checks every Proth witness, residue and gap through the first crossing of $10^{27}$. The [second implementation](scripts/proth_accel.cpp) regenerates each initial rung and replays all 7,056 segments across the classes, checking each end against the next saved state. Both use the same specification and v0.3.0 data.

Each job compares the regenerated summary and checkpoints byte for byte and logs its summary and elapsed time. The aggregate checks all 112 output files, replays samples in Python and runs Lean kernel replay and an axiom audit. The [author run](proth_ladder/reproduction.tsv) matched all 28 final digests and 7,084 checkpoint rows. [Reproduction commands](proth_ladder/README.md) are available for independent checks.

Please reassess the fixed seed $\{3,5,7,11\}$ using the full regeneration and the unchanged conditional Lean theorem `Erdos471.erdos_471_ulam_seed_from_proth_ladder_28`.

<!-- Before submission, add the immutable commit, successful tag run and per-job links and durations. -->
