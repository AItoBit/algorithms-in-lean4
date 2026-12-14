# Topic 14 · The Stack Abstract Data Type

[Functional Programming with Haskell — Topic 14 lecture notes (in Spanish)](https://jaalonso.github.io/materias/PFconHaskell/temas/tema-14.html)

A stack removes the most recently pushed value first. For example, pushing 3, 2 and 1 gives `1|2|3|-`. Popping once leaves `2|3|-`.

## What Lean checks

`StackOps` separates the five operations from their representation. `Stack.laws` and `ListStack.laws` prove all four laws for every element type and every stack.

| Lecture operation | Lean | Behavior |
| --- | --- | --- |
| `vacia` | `empty` | Contains no elements. |
| `apila` | `push` | Adds a value at the top and makes the stack nonempty. |
| `cima` | `top?` | Returns the last value pushed, or `none` on an empty stack. |
| `desapila` | `pop?` | Undoes a push, or returns `none` on an empty stack. |
| `esVacia` | `isEmpty` | Tests for emptiness. |

The inductive stack and the list-backed stack convert into one another in both directions. The conversion proofs cover every operation, the printed form and the right-fold generator.

## Run the examples and check the proofs

From this folder, with Lean 4.24.0 and Lake installed, run

```sh
lake build
lake exe stack_tests
lake env lean Audit.lean
```

[Stacks.lean](Stacks.lean) imports only Lean core. [Tests.lean](Tests.lean) contains executable examples and 100 reproducible cases (seed 14). [Audit.lean](Audit.lean) checks the theorem signatures and prints their axiom dependencies.

## Source

Adapted in Lean 4 from [José A. Alonso Jiménez, *Programación funcional con Haskell*, Tema 14](https://jaalonso.github.io/materias/PFconHaskell/temas/tema-14.html). The original lecture notes are available in Spanish under [CC BY-NC-SA 2.5 ES](https://creativecommons.org/licenses/by-nc-sa/2.5/es/).
