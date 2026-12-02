# OEIS A000521: Lean proofs for the j-invariant coefficients

This Lean 4 development proves strict log-concavity and strictly decreasing consecutive ratios for the coefficients of the modular j-invariant. It also proves the Rademacher expansion used in the argument, rather than taking it as a hypothesis.

Write `j(q) = q⁻¹ + Σ_{n≥0} cₙ qⁿ`, with `c₀ = 744` and `c₁ = 196884`. The development works with the integral formal power series for `qj` and uses `a n` for `cₙ`.

## Main results

- `OMA.S_oeis_a000521.a_rademacher_real`: the Rademacher expansion for every `n ≥ 1`.
- `OMA.S_oeis_a000521.a_strict_log_concave`: `cₙ² > cₙ₋₁ cₙ₊₁` for every `n ≥ 1`.
- `OMA.S_oeis_a000521.a_ratio_strict_decreasing`: `cₙ₊₁ / cₙ < cₙ / cₙ₋₁` for every `n ≥ 1`. All coefficients are positive.

The proof connects the formal q-series to the analytic modular function. It derives the Rademacher expansion using Farey arcs, formal Kloosterman-sum bounds, and a contour integral evaluated by Fourier inversion. Quantitative Bessel estimates give strict log-concavity for `n ≥ 7`; the six initial cases are checked exactly in Lean.

## Reproduce the check

Use the [formal-conjectures checkout](https://github.com/google-deepmind/formal-conjectures) at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, with Lean `v4.33.1` and Mathlib at commit `0df444a360eaa60ab8c11dca51a86af692955474`. In that checkout, with the pinned dependencies built, run:

```sh
lake env lean --stdin < /path/to/A000521.lean
```

The file runs these audits:

```lean
#print axioms OMA.S_oeis_a000521.a_rademacher_real
#print axioms OMA.S_oeis_a000521.a_strict_log_concave
#print axioms OMA.S_oeis_a000521.a_ratio_strict_decreasing
```

All three report exactly `[propext, Classical.choice, Quot.sound]`. They do not depend on `sorryAx`.

## Odd eighth-power indices

For every odd natural number `s`, the formalized congruence is `c(s^8) ≡ 20 (mod 32)`. In particular, `c(s^8)` is not a perfect power, for any integer base and exponent `k ≥ 2`. The result requires no modular-congruence or theta identities as assumptions.

The standalone file [A000521FourSquaresConclude.lean](A000521FourSquaresConclude.lean) proves:

- `A000521OddEighthAssembly.coeff_odd_eighth_mod32_unconditional`
- `A000521OddEighthAssembly.no_perfect_power_odd_eighth_unconditional`

The proof combines specializations of the Jacobi triple product, a count of representations by two squares in the Gaussian integers, and an even-degree theta-series identity modulo 32. The source preserves the MIT license and attribution for [Axiom Math's upstream Jacobi triple product proof](https://github.com/AxiomMath/RogersRamanujan-artifacts/blob/main/jacobi-triple-product/solution.lean).

Run the standalone check in the same pinned environment:

```sh
lake env lean --stdin < /path/to/A000521FourSquaresConclude.lean
```

Both results and `A000521FourSquaresConclude.fourSquaresMod32` were checked without warnings or `sorry`. `#print axioms` reports only `[propext, Classical.choice, Quot.sound]`.

## Kolberg’s congruence modulo 25

The standalone replay [A000521KolbergMod25.lean](A000521KolbergMod25.lean) checks the following results in Lean 4:

- `OMA.A000521Mod25.kolbergMod25_a000521`: for every `n ≡ 2 or 3 (mod 5)`, `c(n) ≡ 10 n σ₁(n) (mod 25)`, where `σ₁` is the sum of divisors.
- `OMA.A000521Mod25.no_perfect_power_prime_a000521`: for every prime `p ≡ 2 or 3 (mod 5)`, `c(p)` is not a perfect power. Its residue modulo 25 is respectively 10 or 20.
- `OMA.A000521Mod25.no_perfect_power_two_pow_a000521`: for every `t ≥ 0`, `c(2^(4t+1))` is not a perfect power. Its residue modulo 25 is 10.

The formalization follows the projection argument in [H.-F. Aas’s proof of Kolberg’s congruence, equation (1.8)](https://www.mscand.dk/article/download/10717/8738/29666#page=1). It establishes the Euler-product congruence and the coefficient comparison over `ZMod 5`, rather than using the classical congruence as a hypothesis. The replay includes its dependencies so it can be checked as one file; the existing proof files are unchanged.

Run in the same pinned environment:

```sh
lake env lean --stdin < /path/to/A000521KolbergMod25.lean
```

The replay was checked with Lean `v4.33.1` and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, with no warnings or `sorry`. The axiom audits for the three new theorems report exactly `[propext, Classical.choice, Quot.sound]`.

## Infinitely many coefficients nonzero modulo 7 and 13

These are two cases of [MathOverflow 257886, part 1](https://mathoverflow.net/questions/257886).
For each of `p = 7` and `p = 13`, Lean proves that infinitely many `n ≥ 0` satisfy `p ∤ c(n)`:

- [A000521InfinitelyManyMod7.lean](A000521InfinitelyManyMod7.lean): `A000521Mod7.infinitely_many_coefficients_not_dvd_seven`.
- [A000521InfinitelyManyMod13.lean](A000521InfinitelyManyMod13.lean): `A000521Mod13.infinitely_many_coefficients_not_dvd_thirteen`.

The proof modulo 7 uses arbitrarily long zero blocks in the discriminant
series and a backwards recurrence. The proof modulo 13 uses the
weight-12 Eisenstein identity, [formal logarithmic differentiation](A000521EulerLogDerivative.lean)
and a [finite-state recurrence](A000521Periodic.lean) for the divisor-sum series.
Neither result assumes any unproved congruence. These files retain the independent proofs for 7 and 13; the next section gives a separate proof for all primes.

The repository pins Lean and Mathlib in `lean-toolchain` and the Lake files.
From the repository root, run:

```sh
lake exe cache get
lake build
```

The build checks both new modules and the earlier standalone proofs, with
Lean warnings treated as errors. The new files include `#print axioms`
audits for both infinitude theorems.

## All primes: MathOverflow 257886, part (1)

For every prime `p`, infinitely many coefficients `c(n)` are nonzero modulo
`p`. The two formal statements are:

- [A000521AllPrimes.lean](A000521AllPrimes.lean):
  `A000521AllPrimes.infinitely_many_coefficients_not_dvd_prime`.
- [A000521MO257886.lean](A000521MO257886.lean):
  `OMA.S_mo_257886.all_prime_counts_tendsto`, the first conjunct of the proposed
  [Left to Solve statement](https://github.com/lefttosolve2/open-math-agents/blob/a2d5f43c7241c411dc45072417560c1a677d9f1f/statements/mo-257886.lean).
  Its counting-series definitions are reproduced from PR #155861 (credit:
  @neoKMS0); the local module contains no placeholder for the full conjecture.

The cases 2 and 3 use triangular and pentagonal series. For primes at least
5, Ramanujan's differential identities force eventual periodicity of the
divisor-sum sequence if only finitely many coefficients of `qj` are nonzero.
Prime-power divisor sums contradict that periodicity. The all-prime result
is known from [Voloch's transcendence theorem](https://www.math.canterbury.ac.nz/~f.voloch/Pdfs/trans.pdf);
the Lean proof here uses the differential identities instead.

Both theorems are included in `lake build` and audited by `#print axioms`.
The eventual linear lower bound for `p = 2` in part (2) is not proved here.

## Parity reduction: MathOverflow 257886, part (2)

[A000521Mod2Reduction.lean](A000521Mod2Reduction.lean) gives an exact relation:
for x ≥ -1, `coefficientCount 2 x` equals the count of odd three-coloured
partition coefficients through ⌊(x + 1)/8⌋. The theorem
`linear_lower_bound_iff_colored_partitions` proves that the proposed eventual
linear bound is equivalent to such a bound for the partition coefficients;
`coloredPartitions_map` identifies the counting series with the reduction
of the integral three-coloured partition series. This does not prove either
linear bound. The module is included in `lake build` and audits its theorems
with `#print axioms`.

## Scope

This proves the decreasing-ratio part of [OEIS A000521](https://oeis.org/A000521). The perfect-power formalizations cover odd eighth-power indices, prime indices congruent to 2 or 3 modulo 5, and indices of the form `2^(4t+1)`. Zhi-Wei Sun's conjecture that none of the coefficients `cₙ` for `n ≥ 0` is a perfect power remains open in general. The combined [Left to Solve problem](https://lefttosolve.com/p/oeis-a000521) is not claimed as solved, and this result does not assert H2 as stated in [PR #117438](https://github.com/lefttosolve2/open-math-agents/pull/117438).

## Provenance

The formal definitions of `D`, `E4`, `qj` and `a` and associated statement comments are reproduced from the [upstream Lean statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a000521.lean). See `LICENSE.upstream` for the license on that source material. The decreasing-ratio result is known from [Li's paper on the coefficients of the j-function](https://arxiv.org/abs/2506.19292); this repository concerns its Lean formalization.
