import TopDown

open Topic23

variable {α : Type} [LE α] [DecidableLE α] [Std.IsLinearOrder α]

example (xs : List α) :
    (Sorting.mergeSort xs).Perm xs ∧ (Sorting.mergeSort xs).Pairwise (· ≤ ·) :=
  Sorting.mergeSort_correct xs

example (xs : List α) :
    (Sorting.quickSort xs).Perm xs ∧ (Sorting.quickSort xs).Pairwise (· ≤ ·) :=
  Sorting.quickSort_correct xs

example {S : Type} (next : S → List S) (goal : S → Bool) (x y : S) (depth : Nat) :
    y ∈ Search.dfs next goal depth x ↔ Search.Hit next goal depth x y :=
  Search.mem_dfs_iff

example (n : Nat) (s : Queens.Board) (h : s ∈ Queens.solutions n) :
    s.length = n ∧ s.Pairwise (fun a b => Queens.compatible a b = true) :=
  ⟨(Queens.solution_correct h).1, (Queens.solution_correct h).2.1⟩

example {budget : Nat} {s : Puzzle.Path} (h : s ∈ (Puzzle.solve budget).solutions) :
    s.current = Puzzle.target ∧ Puzzle.Legal s :=
  Puzzle.solve_sound h

example {n : Nat} {coins : List Nat} (h : Coins.change? n = some coins) :
    coins.sum = n := (Coins.change_correct h).1

#print axioms Sorting.mergeSort_split
#print axioms Sorting.quickSort_split
#print axioms Sorting.merge_correct
#print axioms Sorting.mergeSort_correct
#print axioms Sorting.quickSort_correct
#print axioms Search.mem_dfs_iff
#print axioms Search.dfs_sound
#print axioms Search.dfs_invariant
#print axioms Queens.solution_correct
#print axioms Knapsack.choose_spec
#print axioms Knapsack.fold_spec
#print axioms Knapsack.best_spec
#print axioms Knapsack.candidate_feasible
#print axioms Knapsack.solve_spec
#print axioms Search.mem_insert
#print axioms Search.mem_enqueue
#print axioms Search.insert_sorted
#print axioms Search.enqueue_sorted
#print axioms Search.run_sound
#print axioms Puzzle.solve_sound
#print axioms Coins.change_correct
#print axioms Prim.tree_spec
