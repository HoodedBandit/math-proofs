# Second moments of common offsets in integer sets

[Watermarked paper](../../papers/Common-Offsets-Watermarked.pdf) · [All four papers](../../README.md)

TheHoodedBandit · @hoodedbandit4u · 27 December 2026

This is an independent finite theorem project. It does not import the analytic manuscript or use estimates on primes. The revised article proves the following implications under the hypotheses printed in each statement.

| Result | Lean source and declarations |
| --- | --- |
| Local widths and the path lemma | Incidence, Local and Family. See `path_count`, `path_total`, `family`, `local_offsets` and `solve`. |
| Single-line configuration | Example, `equality_case` |
| Projected coordinates | Projected, `projected_offsets`, `restricted_le` and `triangle` |
| Separated translates | Stacks, `stack_plane`, `mass_stack`, `restricted_stack`, `cost_stack` and `translated_example` |
| Uniform widths | Family, `plane_sum` and `uniform` |
| Marked offsets | Gram and Transfer, `gram`, `packed`, `kernel_bound` and `transfer` |
| Unique meeting | Classes, `canonical_cover`, `line_count`, `coprime_meeting` and `class_bound` |

The projected cost comparison `restricted_le` is stated per configuration. Sum over the index set for the displayed comparison. The code states the translated example for every finite set of integer shifts. All widths are two, so the elementary line count also gives equality. This construction compares the two costs in the paper. Priority is unestablished.

## Reproduce the proof audit

This directory is its own project. Use a Bash shell, Git, Python 3.10 or newer, elan and Lean 4.19.0. The pinned Mathlib release is v4.19.0. From this directory, after extracting the archive, run

```bash
lake update
lake exe cache get
lake env bash verify.sh
```

The first two commands obtain dependencies. The recorded check used a preconfigured Lean and Mathlib environment and the same verification script. It builds project modules from source into a fresh temporary directory with warnings treated as errors. It compares the theorem inventory with the output of `#print axioms` and accepts only `propext`, `Classical.choice` and `Quot.sound`. See the [recorded kernel audit](audit/kernel.txt) and the [theorem index](../THEOREMS.md).
