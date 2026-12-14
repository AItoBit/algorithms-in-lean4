# Topic 15 · The Queue Abstract Data Type

[Functional Programming with Haskell — Topic 15 lecture notes (in Spanish)](https://jaalonso.github.io/materias/PFconHaskell/temas/tema-15.html)

A FIFO queue enqueues at the back and removes from the front. The lecture's generator uses a right fold, so `ofList [1,2,3]` enqueues 3 first and prints `C [3,2,1]`.

## What Lean checks

- `QueueLaws` states the six FIFO laws, three validity laws and existence of a front element for nonempty queues. `ListQueue.laws` and `TwoListQueue.laws` prove them. `front?` and `dequeue?` return `none` on empty input.
- `ListQueue` stores items in removal order. `TwoListQueue` stores `front` and a reversed `rear`. If the front runs out, `normalize` reverses the rear into the front. The proofs show that normalization preserves the contents and restores validity.
- `TwoListQueue.equal` implements the comparison in the notes. It requires two valid queues with the same contents. `TwoListQueue.Same` is the corresponding proposition. Lean's built-in equality on the two fields compares storage, so two different pairs can be equal as queues.
- `QueueLaws.valid_ofList`, `generated_contents` and `generated_order` prove the generator always builds valid queues in the expected order. The tests drain both implementations after each input and after one extra insertion.

## Run the examples and check the proofs

From this folder, with Lean 4.24.0 and Lake installed, run

```sh
lake build
lake exe queue_tests
lake env lean Audit.lean
```

[Queues.lean](Queues.lean) uses the Lean distribution without external packages. [Tests.lean](Tests.lean) contains executable examples and 100 reproducible cases (seed 15). [Audit.lean](Audit.lean) checks the theorem signatures and prints their axiom dependencies.

## Source

Adapted in Lean 4 from [José A. Alonso Jiménez, *Programación funcional con Haskell*, Tema 15](https://jaalonso.github.io/materias/PFconHaskell/temas/tema-15.html). The original lecture notes are available in Spanish under [CC BY-NC-SA 2.5 ES](https://creativecommons.org/licenses/by-nc-sa/2.5/es/).
