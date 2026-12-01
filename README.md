# A000521: Lean checkpoint for strict log-concavity

This is a machine-checked partial result for [Left to Solve's A000521 problem](https://lefttosolve.com/p/oeis-a000521). It uses the integer power-series definition from the [upstream statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a000521.lean). On the ratio side this is a reduction to a single explicit identity; it is not a solution of the full registered problem. No proof PR against the registered main theorem is being made.

## Checked results

- Every coefficient cₙ for n ≥ 0 is positive. The first eight coefficients and the first six strict log-concavity inequalities are derived directly from the defining power series.
- For the explicit Kloosterman sums, Lean proves the global bound `2 * τ(k) * k^(3/4)`, absolute convergence of the weighted tail and a bound of 48 for its sum. The proof uses the fourth moment over prime fields, a prime-power phase split and the Chinese remainder theorem.
- The Bessel/Poisson remainder estimate and curvature argument reduce strict log-concavity for every n ≥ 1 and strict decrease of successive ratios to **one** explicit premise: the exact Rademacher series identity for these coefficients, starting at n = 6. The proof does not assume a Kloosterman bound or Li's analytic error lemma.
- A separate Lean file matches all coefficients of the formal E₄ with Mathlib's analytic q-expansion. The corresponding coefficient match for Δ/q and the exact Rademacher identity are still open in this formalization. The perfect-power question is separate and is not addressed here.

## Reproduce

Use the [formal-conjectures checkout](https://github.com/google-deepmind/formal-conjectures) at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, with Lean `v4.33.1` and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. In that checkout, with dependencies built, run:

```sh
lake env lean /path/to/A000521.lean
lake env lean /path/to/E4Bridge.lean
```

The source was checked with the pinned environment; `#check` displays the remaining premise and `#print axioms` lists only `propext`, `Classical.choice`, and `Quot.sound`.

References: [Sun's question](https://mathoverflow.net/questions/484846/on-the-coefficients-of-the-j-function), [Li's paper on the coefficients of the j-function](https://arxiv.org/abs/2506.19292), and the [related reduction PR #117438](https://github.com/lefttosolve2/open-math-agents/pull/117438). The mathematical ratio result is known from Li; this checkpoint concerns its Lean formalization.

## Provenance

The formal definitions of `D`, `E4`, `qj` and `a` and associated statement comments are reproduced from the upstream Left to Solve Lean statement. See `LICENSE.upstream` for the license on that source material.
