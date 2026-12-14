# Algorithms in Lean 4

Learn how to implement an algorithm, state what it should do and prove that its code meets the specification. This repository adapts [José A. Alonso Jiménez’s functional programming lectures](https://jaalonso.github.io/materias/PFconHaskell/temas.html) into English-language Lean projects.

**15 standalone projects** · **Lean 4.24.0** · **1,500 reproducible test cases** · [Topic index](#topic-index) · [Visual galleries](#visual-galleries)

## Start with a stack

Install Lean and Lake through [Elan](https://github.com/leanprover/elan). Each project pins its own toolchain and uses only the libraries bundled with Lean. Run Lake inside the topic folder.

```sh
git clone https://github.com/AItoBit/algorithms-in-lean4.git
cd "algorithms-in-lean4/Topic 14 - The Stack Abstract Data Type"
lake build
lake exe stack_tests
lake env lean Audit.lean
```

The first check below reads a specific value. The proof that follows applies to every element type, every value and every stack. It uses the law that popping immediately after a push recovers the original stack.

```lean
import Stacks

open Topic14

#guard (Stack.push 7 (.empty : Stack Nat)).top? == some 7

example {α : Type} (x : α) (s : Stack α) :
    (Stack.push x s).pop? = some s :=
  Stack.laws.pop_push x s
```

Read the [stack implementation](Topic%2014%20-%20The%20Stack%20Abstract%20Data%20Type/Stacks.lean), try the [examples](Topic%2014%20-%20The%20Stack%20Abstract%20Data%20Type/Tests.lean) and inspect the [proof audit](Topic%2014%20-%20The%20Stack%20Abstract%20Data%20Type/Audit.lean).

## Topic index

Choose a topic for its guide and the original Spanish lecture, or open the Lean module directly. Topics 14–28 include code. Topics 29 and 30 currently link to the course materials.

| # | Guide | Lean module | What you can explore |
| ---: | --- | --- | --- |
| 14 | [Stacks](Topic%2014%20-%20The%20Stack%20Abstract%20Data%20Type/) | [Stacks.lean](Topic%2014%20-%20The%20Stack%20Abstract%20Data%20Type/Stacks.lean) | Prove the stack laws for an inductive type and a list, then convert between them. |
| 15 | [Queues](Topic%2015%20-%20The%20Queue%20Abstract%20Data%20Type/) | [Queues.lean](Topic%2015%20-%20The%20Queue%20Abstract%20Data%20Type/Queues.lean) | Show that rebalancing two lists preserves FIFO order. |
| 16 | [Priority queues](Topic%2016%20-%20The%20Priority%20Queue%20Abstract%20Data%20Type/) | [PriorityQueues.lean](Topic%2016%20-%20The%20Priority%20Queue%20Abstract%20Data%20Type/PriorityQueues.lean) | Prove that the first element is a minimum and that insertion preserves duplicates. |
| 17 | [Sets](Topic%2017%20-%20The%20Set%20Abstract%20Data%20Type/) | [Sets.lean](Topic%2017%20-%20The%20Set%20Abstract%20Data%20Type/Sets.lean) | Derive the same membership laws for three list representations. |
| 18 | [Tables](Topic%2018%20-%20The%20Table%20Abstract%20Data%20Type/) | [Tables.lean](Topic%2018%20-%20The%20Table%20Abstract%20Data%20Type/Tables.lean) | Compare functions, association lists and bounded arrays. Verify histogram counts. |
| 19 | [Binary search trees](Topic%2019%20-%20The%20Binary%20Search%20Tree%20Abstract%20Data%20Type/) | [SearchTrees.lean](Topic%2019%20-%20The%20Binary%20Search%20Tree%20Abstract%20Data%20Type/SearchTrees.lean) | Verify insertion and deletion. Build a minimum-height tree from a sorted list. |
| 20 | [Heaps](Topic%2020%20-%20The%20Heap%20Abstract%20Data%20Type/) | [Heaps.lean](Topic%2020%20-%20The%20Heap%20Abstract%20Data%20Type/Heaps.lean) | Prove that merging leftist heaps preserves order, rank invariants and multiplicities. |
| 21 | [Polynomials](Topic%2021%20-%20The%20Polynomial%20Abstract%20Data%20Type/) | [Polynomials.lean](Topic%2021%20-%20The%20Polynomial%20Abstract%20Data%20Type/Polynomials.lean) | Connect three representations and verify arithmetic with integer coefficients. |
| 22 | [Graph algorithms](Topic%2022%20-%20Graph%20Algorithms/) | [Graphs.lean](Topic%2022%20-%20Graph%20Algorithms/Graphs.lean) | Prove DFS and BFS reachability, study the cut property and test Prim and Kruskal. |
| 23 | [Top-down algorithm design](Topic%2023%20-%20Top-Down%20Algorithm%20Design%20Techniques/) | [TopDown.lean](Topic%2023%20-%20Top-Down%20Algorithm%20Design%20Techniques/TopDown.lean) | Verify merge sort and quicksort. Explore queens, knapsack and a sliding puzzle. |
| 24 | [Dynamic programming](Topic%2024%20-%20Dynamic%20Programming/) | [DynamicProgramming.lean](Topic%2024%20-%20Dynamic%20Programming/DynamicProgramming.lean) | Find optimal matrix parenthesizations, reconstruct shortest routes and compute tours. |
| 25 | [Drawing](Topic%2025%20-%20Drawing%20with%20Haskell%20and%20Gloss/) | [Drawing.lean](Topic%2025%20-%20Drawing%20with%20Haskell%20and%20Gloss/Drawing.lean) | Compose 30 SVG drawings and prove how layering affects their rendering order. |
| 26 | [Fractals](Topic%2026%20-%20Programming%20Fractals%20with%20Haskell%20and%20Gloss/) | [Fractals.lean](Topic%2026%20-%20Programming%20Fractals%20with%20Haskell%20and%20Gloss/Fractals.lean) | Compare six recursive drawings and prove their primitive counts at every depth. |
| 27 | [Animations](Topic%2027%20-%20Creating%20Animations%20with%20Haskell%20and%20Gloss/) | [Animations.lean](Topic%2027%20-%20Creating%20Animations%20with%20Haskell%20and%20Gloss/Animations.lean) | Explore seven scenes and prove structural properties of every frame. |
| 28 | [Complexity analysis](Topic%2028%20-%20Algorithm%20Complexity%20Analysis/) | [Complexity.lean](Topic%2028%20-%20Algorithm%20Complexity%20Analysis/Complexity.lean) | Compare two list reversals and prove discrete Big-O and Θ bounds for recurrences. |
| 29 | [Set and dictionary libraries](Topic%2029%20-%20Set%20and%20Dictionary%20Libraries/) | — | Lecture link only. |
| 30 | [Solving problems with dynamic programming](Topic%2030%20-%20Solving%20Problems%20with%20Dynamic%20Programming/) | — | Lecture link only. |

## Visual galleries

Open a local copy of each `gallery.html` in a browser. The galleries run offline. The folder names retain the original Haskell and Gloss titles. Lean generates the SVG drawings and the Canvas animation program.

| Gallery | Try this | Regenerate in its topic folder |
| --- | --- | --- |
| [Drawings](Topic%2025%20-%20Drawing%20with%20Haskell%20and%20Gloss/gallery.html) | Compare the two overlapping squares with their layer order reversed. | `lake exe drawing_tests --gallery` |
| [Fractals](Topic%2026%20-%20Programming%20Fractals%20with%20Haskell%20and%20Gloss/gallery.html) | Change the depth from 0 to 6 and compare the Koch and dragon curves. | `lake exe fractal_tests --gallery` |
| [Animations](Topic%2027%20-%20Creating%20Animations%20with%20Haskell%20and%20Gloss/gallery.html) | Pause the moving circle at 18 seconds to see it reach the center. | `lake exe animation_tests --gallery` |

## How to verify the results

- **Proofs** live alongside the definitions. `lake build` checks the module and the fixed examples in `Tests.lean`.
- **Tests** exercise 100 generated cases per project. The random seed is the topic number, so failures can be reproduced.
- **Audits** check selected theorem signatures and use `#print axioms` to report their dependencies. The projects contain no `sorry`, `admit` or custom axioms. The audits report only Lean’s standard `propext`, `Classical.choice` and `Quot.sound` where needed.

Each guide describes the scope of its proofs. For example, [Topic 22](Topic%2022%20-%20Graph%20Algorithms/) proves a cut exchange theorem and tests the spanning trees produced by Prim and Kruskal. A general optimality proof for those two implementations remains open here.

To build and check every implemented topic, run this in a POSIX shell from the repository root.

```sh
set -e
for project in Topic*/lakefile.toml
do
  (
    cd "$(dirname "$project")"
    lake build
    ./.lake/build/bin/*_tests
    lake env lean Audit.lean
  )
done
```

## License

The repository uses the [Apache License 2.0](LICENSE). The linked lecture notes remain subject to their authors’ terms.
