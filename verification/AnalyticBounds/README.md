# Integral and counting bounds for even smooth numbers

TheHoodedBandit · Lean 4.19.0 and Mathlib v4.19.0

This supplement to [the even smooth numbers paper](../../papers/Even-Smooth-Numbers-Watermarked.pdf) proves the first of the eight inequalities in the table on page 17 for the continuous integrals in equation (7). The proof uses neither the Python numerical output nor a hypothesis about the distribution of the integers.

## The main gain

[MainTerm](AnalyticBounds/MainTerm.lean) proves `21158410 ≤ 10^9 * mainGain`. The stronger lower bounds used in the proof are in billionths.

| Component | Lower bound | Lean proof |
| --- | ---: | --- |
| Prime list, with multiplicity two | 11,856,560 | [prime_gain_lower](AnalyticBounds/Harmonic.lean) |
| Products of two small primes | 6,812,339 | [semiprime_gain_lower](AnalyticBounds/Gain.lean) |
| Products of three small primes | 2,491,000 | [triple_gain_lower](AnalyticBounds/MainTerm.lean) |
| Total | **21,159,899** | [main_gain_lower](AnalyticBounds/MainTerm.lean) |

The prime integral uses exponent units. The other integrals use ticks of one millionth. Harmonic measure is unchanged by this rescaling. The linear gain factor in ticks is divided by one million. The shift in the gain is 101836 ticks, from $1 - 2(0.399479) - 2(0.049603)$.

1. [Harmonic](AnalyticBounds/Harmonic.lean) bounds the logarithm by a finite odd series with a geometric remainder. [Cells](AnalyticBounds/Cells.lean) and [Sigma](AnalyticBounds/Sigma.lean) justify outward rounding on the one-tick grid. The latter derives the logarithmic formula for the half-convolution of two harmonic densities from its integral.
2. [Primitive](AnalyticBounds/Primitive.lean), [Evaluation](AnalyticBounds/Evaluation.lean) and [Semiprimes](AnalyticBounds/Semiprimes.lean) give a direct alternative to adding the rounded cells. On the semiprime range the cubic approximation to $1/v$ has relative error $(1-v/143000)^4$. Splitting at 137700 ticks gives two exact antiderivative evaluations. In particular $q_2$ lies between 0.167720703 and 0.167721376.
3. [Triangle](AnalyticBounds/Triangle.lean) exchanges the order of integration on the triangular domain. [Triples](AnalyticBounds/Triples.lean) uses this to express the three-prime density as the cumulative two-prime mass divided by the total exponent. No upper cutoff is lost because $148827-2(12000)<125700$.
4. [Cumulative](AnalyticBounds/Cumulative.lean) integrates a lower approximation with a proved logarithm remainder. [Lower](AnalyticBounds/Lower.lean) gives a polynomial minorant on the full triple range. [MainTerm](AnalyticBounds/MainTerm.lean) integrates it and combines the three terms.

## Counting actual integers

[Divisors](AnalyticBounds/Divisors.lean) proves the list-size restrictions of §10 for all sufficiently large real starting points. For every eligible quotient of a nonsmooth interval member there are at most four prime choices. Four such choices preclude any composite choice.

[Multiples](AnalyticBounds/Multiples.lean) counts actual multiples in a half-open interval and bounds the error for arbitrary real weights. For moduli at most $x^{0.39947901}$ and grouped weights of magnitude at most $x^{0.0000005}$ the absolute error divided by $x^{0.399480}$ is at most $x^{-0.00000049}$ for $x\ge 1$. The uniform limit is proved as well.

## Remaining obligations

The other seven integral bounds, the arithmetic distribution estimates for the full range, and the assembly of the signed counts remain open in Lean. The first entry of the integral table alone does not give the corresponding lower bound for an integer count. The original [conditional density theorem](../SmoothIntervals/SmoothIntervals/Smooth.lean#L76) and [conditional matching theorem](../PrimeIntervals/PrimeIntervals/Chain.lean#L163) retain all their hypotheses.

## Reproduction

Run the following from this directory with the pinned toolchain.

```bash
lake update
lake exe cache get
lake env bash verify.sh
```

The [kernel transcript](audit/kernel.txt) records the check of each local theorem. The root verification script also runs this project. The original source files, audit transcripts and watermarked papers are preserved.
