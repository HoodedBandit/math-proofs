# Limits of signed pair corrections for counting smooth integers

[Watermarked paper](../../papers/Signed-Pair-Sieve-Watermarked.pdf) · [All four papers](../../README.md)

TheHoodedBandit · @hoodedbandit4u · 27 December 2026

This is an independent finite theorem project. All 23 rows are in Polynomial. The 230 row, indicator and prime-count cases use Lean kernel reduction. The quadratic argument handles unbounded auxiliary-divisor counts. The paper's final page maps results to theorem names. The denominator is D, the field named n on a row holds the coefficient ν and the field penalty holds λ. The field u on a trial is the cost z, distinct from the row coefficient u.

The precise limit is proved by `cap_dominance` and `elementary`. With the same pointwise data, the unweighted lower estimate cannot exceed the stronger of two elementary counts. The varying-parameter counting inequality is `variable_sieve`. The corresponding weighted limitation is `weighted_dominance`. This restriction concerns pointwise information. It does not settle whether one can estimate polynomial sums more efficiently from aggregate analytic information.

Run `python3 -B check_manuscript.py` to cross-check all integer coefficients, including the penalties and the convex tails. This independent Python test supplies no Lean premise.

The [source excerpt](audit/manuscript-excerpt.txt) supplies the formulas or rows used by `check_manuscript.py`. This check reads selected lines from the manuscript source. It does not parse the PDF.

## Reproduce the proof audit

This directory is its own project. Use a Bash shell, Git, Python 3.10 or newer, elan and Lean 4.19.0. The pinned Mathlib release is v4.19.0. From this directory, after extracting the archive, run

```bash
lake update
lake exe cache get
lake env bash verify.sh
```

The first two commands obtain dependencies. The recorded check used a preconfigured Lean and Mathlib environment and the same verification script. It builds project modules from source into a fresh temporary directory with warnings treated as errors. It compares the theorem inventory with the output of `#print axioms` and accepts only `propext`, `Classical.choice` and `Quot.sound`. See the [recorded kernel audit](audit/kernel.txt) and the [theorem index](../THEOREMS.md).
