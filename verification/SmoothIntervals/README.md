# Positive density of even smooth numbers in short intervals

[Watermarked paper](../../papers/Even-Smooth-Numbers-Watermarked.pdf) · [All four papers](../../README.md)

TheHoodedBandit · @hoodedbandit4u · 27 December 2026

**Proposed result.** The paper argues for a positive proportion of even x^0.399479-smooth integers in each interval (x,x+x^0.399480] for all sufficiently large real x. The application to prime representatives is separate. The proposed prime-gap implication also assumes Grimm's conjecture.

**Formal boundary.** The density deduction in Smooth.lean uses `Enclosed q`, positivity of a constant and `Distribution q C`. The inequalities in `Enclosed` constrain eight numbers. Identifying them with the integrals, certifying the enclosures and proving the distribution estimates for actual factorizations remain open in Lean. The companion finite paper addresses a different question about pointwise information. Its limitation supplies neither a proof nor a disproof of the proposed aggregate analytic estimates.

This formalization has its own proof files, audit and numerical replays. It can be built without the finite paper. The legacy namespace Grimm is retained so the existing theorem names remain stable.

## Independent arithmetic checks

Run `python3 -B check_table.py` and `python3 -B check_manuscript.py` to compare rows, penalties, tail bounds and the printed surplus. Then run `python3 -B replay.py` to replay the two saved logs. The main entry point for this article is `python3 -B replay/isolated_stars_check.py`. The helper files may have other defaults. The separately rounded components sum to 4048 billionths. The remaining 48 billionths after allowing for formal errors describe the normalized comparison, without determining a density constant.

The [source excerpt](audit/manuscript-excerpt.txt) supplies the formulas or rows used by `check_manuscript.py`. This check reads selected lines from the manuscript source. It does not parse the PDF.

## Reproduce the proof audit

This directory is its own project. Use a Bash shell, Git, Python 3.10 or newer, elan and Lean 4.19.0. The pinned Mathlib release is v4.19.0. From this directory, after extracting the archive, run

```bash
lake update
lake exe cache get
lake env bash verify.sh
```

The first two commands obtain dependencies. The recorded check used a preconfigured Lean and Mathlib environment and the same verification script. It builds project modules from source into a fresh temporary directory with warnings treated as errors. It compares the theorem inventory with the output of `#print axioms` and accepts only `propext`, `Classical.choice` and `Quot.sound`. See the [recorded kernel audit](audit/kernel.txt) and the [theorem index](../THEOREMS.md).
