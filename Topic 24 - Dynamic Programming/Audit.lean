import DynamicProgramming

open Topic24

example (n : Nat) : fib n = fibR n := fib_correct n
example (ds : Array Nat) : matrixChain? ds = matrixChainDC? ds := matrixChain_agree ds
example (g : Weights) (i j : Nat) (hi : i ≤ g.size) (hj : j ≤ g.size)
    (r : Route) (h : atRoute (floyd g) i j = some r) :
    Allowed g g.size i j r ∧ ∀ q, Allowed g g.size i j q → r.cost ≤ q.cost := by
  refine ⟨floyd_sound g hi hj (Nat.le_refl _) h, ?_⟩
  intro q hq
  obtain ⟨a,ha,le⟩ := floyd_minimal g hq hi hj (Nat.le_refl _)
  have he : some r = some a := h.symm.trans ha
  exact Option.some.inj he ▸ le
example (g : Weights) (r : Route) (h : salesman g = some r) :
    Tour g (Mask.full (g.size-1)) g.size r ∧
    ∀ q, Tour g (Mask.full (g.size-1)) g.size q → r.cost ≤ q.cost :=
  salesman_optimal g h

#print axioms Topic24.dynamic_size
#print axioms Topic24.dynamic_get
#print axioms Topic24.dynamic_spec
#print axioms Topic24.fib_table
#print axioms Topic24.fib_correct
#print axioms Topic24.fibPair_correct
#print axioms Topic24.fibStream_correct
#print axioms Topic24.best_le
#print axioms Topic24.best_attained
#print axioms Topic24.best_congr
#print axioms Topic24.cell_correct
#print axioms Topic24.direct_feasible
#print axioms Topic24.direct_le
#print axioms Topic24.plan_optimal
#print axioms Topic24.matrixChain_agree
#print axioms Topic24.at_grid
#print axioms Topic24.choose_le_left
#print axioms Topic24.choose_le_right
#print axioms Topic24.floyd_sound
#print axioms Topic24.floyd_minimal
#print axioms Topic24.Mask.mem_iff
#print axioms Topic24.Mask.mem_full
#print axioms Topic24.Mask.mem_insert
#print axioms Topic24.Mask.mem_erase
#print axioms Topic24.Mask.erase_lt
#print axioms Topic24.cheapest_mem
#print axioms Topic24.cheapest_le
#print axioms Topic24.weight_bounds
#print axioms Topic24.tour_eq
#print axioms Topic24.tour_sound
#print axioms Topic24.tour_minimal
#print axioms Topic24.salesman_optimal
