# Topic 21 · The Polynomial Abstract Data Type

[Functional Programming with Haskell — Topic 21 lecture notes (in Spanish)](https://jaalonso.github.io/materias/PFconHaskell/temas/tema-21.html)

Polynomials have integer coefficients and natural-number exponents. The zero polynomial has degree 0. Adding a term at an existing exponent combines the coefficients and removes the term if they cancel.

## Representations and laws

The inductive term chain, dense list of coefficients and sparse list of exponent–coefficient pairs share a normalized coefficient model. Each representation has an encoder and decoder with round-trip proofs. This lets the three representations share arithmetic and proofs. For example, the dense form of `6*x^4 - 5*x^2 + 4*x - 7` is `[6,0,-5,4,-7]`, correcting the coefficient printed in §2.2.

- `Codec.laws` proves all six interface laws. They include reconstruction from the degree, leading coefficient and remainder, and the behavior of a new nonzero term above the current degree.
- Addition combines corresponding coefficients. Multiplication uses a finite convolution. The proofs cover the additive identity, commutativity of addition and multiplication, distributivity, the multiplicative identity and additivity of differentiation.
- The examples exercise cancellation, evaluation at positive and negative inputs, roots and derivatives. Random tests additionally compare evaluation of sums and products to the corresponding integer operations. The random generator is limited to 40 recursive steps.

## Run the examples and check the proofs

From this folder, with Lean 4.24.0 and Lake installed, run

```sh
lake build
lake exe polynomial_tests
lake env lean Audit.lean
```

[Polynomials.lean](Polynomials.lean) uses the Lean distribution without external packages. [Tests.lean](Tests.lean) contains executable examples and 100 reproducible cases (seed 21). [Audit.lean](Audit.lean) checks the theorem signatures and prints their axiom dependencies.

## Source

Adapted in Lean 4 from [José A. Alonso Jiménez, *Programación funcional con Haskell*, Tema 21](https://jaalonso.github.io/materias/PFconHaskell/temas/tema-21.html). The original lecture notes are available in Spanish.
