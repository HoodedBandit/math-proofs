# Distinct prime divisors in intervals of logarithmic length

[Watermarked paper](../../papers/Distinct-Prime-Representatives-Watermarked.pdf) · [All four papers](../../README.md)

TheHoodedBandit · @hoodedbandit4u · 27 December 2026

**Proposed result.** The paper argues for distinct prime representatives through length (log X)^3.68812 for every sufficiently large X. The proof sequence joins the initial selection, common offsets and marked paths. The final section applies the proposed theorem to runs of composites.

**Formal boundary.** The endpoint theorem in Chain.lean is `Grimm.Endpoint.conditional_matching`. Its type requires `Extraction`. Lean verifies a finite reduction and derives the contradiction from this hypothesis. The hypothesis asks for analytic consequences of arbitrarily large failures of matching. Proving it is a substantial open obligation in this formalization. The accompanying finite incidence paper verifies stronger versions of one tool. It does not establish extraction.

This formalization has its own proof files, audit and numerical replays. It can be built without the finite paper. The legacy namespace Grimm is retained so the existing theorem names remain stable.

## Independent arithmetic checks

Run `python3 -B check_manuscript.py` to check selected formulas and the saved multipliers, and `python3 -B replay.py` to replay eight scripts in fresh processes. To print the exact rational linear combinations, run `python3 -B replay/adjacent_endpoint_check.py --show`. The smallest of 27 final margins is 436119/1330450000. Their signs depend on the analytic estimates. The logs alone cannot establish those estimates.

The [source excerpt](audit/manuscript-excerpt.txt) supplies the formulas or rows used by `check_manuscript.py`. This check reads selected lines from the manuscript source. It does not parse the PDF.

## Reproduce the proof audit

This directory is its own project. Use a Bash shell, Git, Python 3.10 or newer, elan and Lean 4.19.0. The pinned Mathlib release is v4.19.0. From this directory, after extracting the archive, run

```bash
lake update
lake exe cache get
lake env bash verify.sh
```

The first two commands obtain dependencies. The recorded check used a preconfigured Lean and Mathlib environment and the same verification script. It builds project modules from source into a fresh temporary directory with warnings treated as errors. It compares the theorem inventory with the output of `#print axioms` and accepts only `propext`, `Classical.choice` and `Quot.sound`. See the [recorded kernel audit](audit/kernel.txt) and the [theorem index](../THEOREMS.md).
