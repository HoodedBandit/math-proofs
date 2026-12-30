# Math Proofs

**TheHoodedBandit** · [@hoodedbandit4u](https://x.com/hoodedbandit4u) · 27 December 2026

When can each integer in a short interval be assigned a different prime divisor? One approach studies how often two progressions hit the same set at the same step. Another counts the integers whose prime divisors all come from a small pool.

This collection pairs four papers with their Lean 4 projects. Two papers prove finite results. Two propose asymptotic bounds whose Lean formalizations still require analytic hypotheses. **Grimm’s conjecture remains open in this work.**

## Papers and proofs

| Paper | Lean project | What the formalization establishes |
| --- | --- | --- |
| [Second moments of common offsets in integer sets](papers/Common-Offsets-Watermarked.pdf) · 5 pp. | [OffsetBounds](verification/OffsetBounds) | Finite second-moment bounds, configurations attaining equality and weighted estimates for marked steps. |
| [Limits of signed pair corrections for counting smooth integers](papers/Signed-Pair-Sieve-Watermarked.pdf) · 6 pp. | [PairSieve](verification/PairSieve) | Optimal marking and limits on pointwise bounds for a family of 23 polynomials, including weighted tests. |
| [Distinct prime divisors in intervals of logarithmic length](papers/Distinct-Prime-Representatives-Watermarked.pdf) · 31 pp. | [PrimeIntervals](verification/PrimeIntervals) | Finite Hall reduction and a conditional deduction of the proposed length $(\log X)^{3.68812}$. |
| [Positive density of even smooth numbers in short intervals](papers/Even-Smooth-Numbers-Watermarked.pdf) · 19 pp. | [SmoothIntervals](verification/SmoothIntervals) | Finite inequalities and a conditional density result for even $x^{0.399479}$-smooth integers in $(x,x+x^{0.399480}]$. |

**Lean supplement.** [Integral and counting bounds](verification/AnalyticBounds) proves the main integral in equation (7) of the even smooth numbers paper is at least 0.021159899. The supplement also proves the local divisor charging bound, finite sieve inequalities, a rounding estimate for small moduli, the residue class large sieve of §12 of the prime representatives paper, and bounds on minimal matching failures. The other seven integral bounds and the full distribution argument remain open in Lean.

[Browse all theorem declarations](verification/THEOREMS.md) · [File checksums](SHA256SUMS)

## Where to begin a review

**Common offsets.** Compare the [local bound](verification/OffsetBounds/OffsetBounds/Family.lean#L69) with the [projected bound and equality example](verification/OffsetBounds/OffsetBounds/Projected.lean#L106). The second bound restricts which coordinates can occur in the count.

**Signed pairs.** The [marking theorem](verification/PairSieve/PairSieve/Optimal.lean#L39) gives the largest available correction. The [dominance inequalities](verification/PairSieve/PairSieve/Dominance.lean#L28) explain its limitations when only pointwise data are available.

**Prime representatives.** [Extraction and conditional_matching](verification/PrimeIntervals/PrimeIntervals/Chain.lean#L154) isolate the step from arbitrarily large matching failures to estimates on limiting parameters. Establishing `Extraction` remains an open formal obligation.

**Even smooth integers.** [conditional_density](verification/SmoothIntervals/SmoothIntervals/Smooth.lean#L76) uses `Enclosed q`, `0 < C` and `Distribution q C`. The remaining integral enclosures and the distribution estimates for the actual counts still need formal proofs. The [prime-gap consequence](verification/SmoothIntervals/SmoothIntervals/Consequences.lean#L31) also assumes Grimm’s conjecture.

## Reproduce the checks

From the repository root, run the offline checks with Python 3.10 or later. They use only the standard library.

```bash
python3 -B scripts/check.py
```

This checks the release hashes, compares theorem names with the saved audits, verifies selected source excerpts and replays ten computations. The excerpts contain the table rows and formulas used by the tests. The calculations are independent of Lean.

For a fresh Lean audit, use Bash on Linux, macOS or WSL with Git, Python 3.10+ and elan. The first run downloads the pinned Lean and Mathlib v4.19.0 dependencies.

```bash
bash scripts/verify-lean.sh
```

The script shares one Mathlib installation across five separate builds. Each project also has its own build instructions. Each audit compiles the modules in a clean temporary directory, treats warnings as errors and checks the axioms reported for each theorem. The permitted dependencies are `propext`, `Classical.choice` and `Quot.sound`. The saved logs in each project's `audit/kernel.txt` record the original runs. A successful audit leaves the hypotheses in each theorem statement intact.

## Attribution and review

TheHoodedBandit used AI assistance in preparing the manuscripts, Lean formalizations and internal reviews. The analytic preprints are offered for independent review. To report a problem, identify the paper and page or the Lean declaration, and include the hypothesis or calculation in question.
