# Topic 28 · Algorithm Complexity Analysis

[Functional Programming with Haskell — Topic 28 lecture notes (in Spanish)](https://jaalonso.github.io/materias/PFconHaskell/temas/tema-28.html)

How much work does it take to reverse a list? Both programs return the same list. For four elements, the append-based version costs **11** units and the accumulator version costs **5**. The proofs extend the comparison to every length, with exact costs `1 + n(n+1)/2` and `1 + n`.

## From programs to bounds

`Cost` is a function from natural input sizes to natural operation counts. `BigO` gives an eventual upper bound up to a constant factor. `Theta` gives both bounds. `SlowerGrowth` expresses proper inclusion of the corresponding Big-O classes.

| Example | What the cost model counts | Proved bound |
| --- | --- | --- |
| Recursive sum | Additions | O(n) |
| Closed-form sum | One fixed arithmetic expression | O(1) |
| Sum of sums | Additions in the inner sums | O(n²) |
| Heron's iteration | Leaves of the unshared recursion tree | O(2ⁿ) |
| Exponentiation by squaring | Nonzero exponents visited | O(log n) |
| List reversal | Recursive steps and, for the slow version, append work | O(n²) and O(n) |

Lean also checks the strict growth hierarchy from constants to powers of three, the closed forms of both sums, the equivalence of the two Heron programs, integer exponentiation and both list reversals. These are unit-operation models. They leave out machine timings, the bit cost of arithmetic, compiler optimizations and numerical convergence.

## Recurrences

The module handles six simple recurrences and two families of master theorems. In the table, `d = ⌊log_c n⌋` for positive inputs. The bounds hold for arbitrary natural input sizes, including sizes between consecutive powers of `c`.

| Recurrence for n ≥ c | Parameter range | Tight bound |
| --- | --- | --- |
| `T(n) = a T(n−c) + b n^k` | `a < 1` | `Θ(n^k)` |
| Same | `a = 1` | `Θ(n^(k+1))` |
| Same | `a > 1` | `Θ(a^⌊n/c⌋)` |
| `T(n) = a T(⌊n/c⌋) + b n^k` | `a < c^k` | `Θ(n^k)` |
| Same | `a = c^k` | `Θ(n^k d)` |
| Same | `a > c^k` | `Θ(a^d)` |

All parameters are natural numbers, so `a < 1` means `a = 0`. Use `c ≥ 1` for subtraction and `c ≥ 2` for division. The lower and equal cases require `b > 0`. Subtraction with `a ≥ 1` assumes positive base costs. The upper division case assumes positive base costs on positive inputs below `c`.

## Reading the numerical examples

- `BigO.bounded_ratios` characterizes the bound by eventually bounded integer quotients when the denominator is eventually positive. The real-valued limit superior is outside this formalization.
- `doubled_budget_at_100` compares exact integers. For the lecture's real-valued growth curves, the largest whole inputs within twice the original budget are 177 for `n log n` and 125 for `n³`. The rounded estimates 178 and 126 exceed that budget. The logarithmic comparison uses `n^n ≤ 100^200`.

## Run the examples and check the proofs

From this folder, with Lean 4.24.0 and Lake installed, run

```sh
lake build
lake exe complexity_tests
lake env lean Audit.lean
```

[Complexity.lean](Complexity.lean) uses the Lean distribution without external packages. [Tests.lean](Tests.lean) contains executable examples and 100 reproducible cases (seed 28). [Audit.lean](Audit.lean) checks the theorem signatures and prints their axiom dependencies.

## Source

Adapted in Lean 4 from [José A. Alonso Jiménez, *Programación funcional con Haskell*, Tema 28](https://jaalonso.github.io/materias/PFconHaskell/temas/tema-28.html). The original lecture notes are available in Spanish.
