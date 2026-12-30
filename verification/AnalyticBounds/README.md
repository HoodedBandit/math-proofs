# Analytic bounds for the two interval problems

TheHoodedBandit · Lean 4.19.0 and Mathlib v4.19.0

This supplement to [the even smooth numbers paper](../../papers/Even-Smooth-Numbers-Watermarked.pdf) proves the first of the eight inequalities in the table on page 17 for the continuous integrals in equation (7). The proof works directly with real integrals. This project also develops the finite sieve in §14 and proves the residue class large sieve of [the prime representatives paper](../../papers/Distinct-Prime-Representatives-Watermarked.pdf), §12.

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

[Upper](AnalyticBounds/Upper.lean) and [TripleMass](AnalyticBounds/TripleMass.lean) prove $q_3\le 0.055248000$ and $q_2+q_3\le 0.222969376$. The pair integral in equation (10) also requires the mass of the common factors.

## Counting actual integers

[Divisors](AnalyticBounds/Divisors.lean) proves the list-size restrictions of §10 for all sufficiently large real starting points. For every eligible quotient of a nonsmooth interval member there are at most four prime choices. Four such choices preclude any composite choice.

[Multiples](AnalyticBounds/Multiples.lean) counts actual multiples in a half-open interval and bounds the error for arbitrary real weights. For moduli at most $x^{0.39947901}$ and grouped weights of magnitude at most $x^{0.0000005}$ the absolute error divided by $x^{0.399480}$ is at most $x^{-0.00000049}$ for $x\ge 1$. The uniform limit is proved as well.

[Records](AnalyticBounds/Records.lean) constructs the record from these two lists, the clipped indicator and the shared semiprimes. A star is encoded by its two distinct divisors in increasing order. Their gcd recovers the common prime. The proof of `actual_admissible` works for every table row and every predicate selecting the shared primes, including the retained cells of §16.1.

[Charging](AnalyticBounds/Charging.lean) shows that a large prime must divide one of the other two factors. For fixed $n,z,P$ the cofactor is unique for each divisor. The weighted number of choices in one orientation is bounded by the charge and hence by the signed expression from the original project. This upper bound allows extra choices by imposing only the upper endpoints on the two factors.

### The finite sieve

[Sieve](AnalyticBounds/Sieve.lean) proves the alternating binomial inequality, the two product bounds, and the dyadic exponent budget $(4B+6)\eta$. [Weights](AnalyticBounds/Weights.lean) controls the elementary symmetric sums by factorial moments. [SieveError](AnalyticBounds/SieveError.lean) proves that one choice of $B$ gives relative harmonic error at most $\varepsilon$ for all finite families of groups with a common bound on their mass and individual weights in $[0,1/2]$. This comparison still needs to be applied to the prime groups and the signed counts.

### Rational differences

[Denominators](AnalyticBounds/Denominators.lean) proves both denominator divisibilities for an equality of two sums of two reduced rational numbers in Lemma 4. With $Q$ the least common multiple of the four denominators and $G$ the product of the six pairwise gcds, the conclusions are $Q^2\mid \prod b_i$ and $Q^8G^2\mid (\prod b_i)^5$.

[NearPairs](AnalyticBounds/NearPairs.lean) and [Differences](AnalyticBounds/Differences.lean) prove spacing of at least $1/(16JN^3)$ for distinct normalized differences. With multiplicities as weights, the count within distance $r$ is at most $1+32rJN^3$ times the sum of the squared multiplicities. Bounding that sum itself still needs the counting argument for exact coincidences.

## Prime representatives

[Heights](AnalyticBounds/Heights.lean) proves the residual product bound for the two selected integers in §2. A minimal failure at the proposed length also satisfies $\log X\le (|s|-1)\,3.68812\log\log X$ when $\log X\ge 1$.

[CharacterSieve](AnalyticBounds/CharacterSieve.lean) proves `residue_class_sieve` for complex coefficients on a single residue class modulo $\ell$ in $[-N,N]$, with moduli at most $Q$ coprime to $\ell$. The factor on the sum of squared coefficient norms is $Q^2+4\pi(1+N/\ell)$.

For squarefree moduli, the condition on a character requires a nontrivial value on the units in each prime component. The proof shows that this kernel condition implies primitivity and works for arbitrary positive moduli with the same condition.

1. [Sampling](AnalyticBounds/Sampling.lean) bounds point values on disjoint right-hand arcs by a mean and an integral of the absolute derivative.
2. [Fourier](AnalyticBounds/Fourier.lean) and [Additive](AnalyticBounds/Additive.lean) prove finite Parseval, differentiate the trigonometric polynomial, and bound the variation.
3. [Fractions](AnalyticBounds/Fractions.lean) proves separation and injectivity after multiplying the reduced numerators by $\ell$.
4. [Gauss](AnalyticBounds/Gauss.lean) obtains the Gauss sum magnitude by Fourier inversion and uses character orthogonality to pass to primitive characters.

## Remaining obligations

The other seven integral bounds, the arithmetic distribution estimates for the full range, and the assembly of the signed counts remain open in Lean. The first entry of the integral table alone does not give the corresponding lower bound for an integer count. The matching argument still needs the logarithmic form estimate, the hybrid large sieve of §15, the two selections and their moment estimates. The original [conditional density theorem](../SmoothIntervals/SmoothIntervals/Smooth.lean#L76) and [conditional matching theorem](../PrimeIntervals/PrimeIntervals/Chain.lean#L163) retain all their hypotheses.

## Reproduction

Keep the sibling projects `PrimeIntervals` and `SmoothIntervals` in place and run the following from this directory with the pinned toolchain.

```bash
lake update
lake exe cache get
lake env bash verify.sh
```

The [kernel transcript](audit/kernel.txt) records the check of each local theorem. The two audit entry points keep the original Hall developments in separate Lean processes. The root verification script also runs this project. The original source files, audit transcripts and watermarked papers are preserved.
