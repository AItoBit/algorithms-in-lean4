import Graphs

open Topic22

variable {V W : Type} [DecidableEq V]

example (g : Graph V W) (s : V) : g.dfsAcc s = g.dfs s :=
  g.dfsAcc_eq_dfs s

example (g : Graph V W) (s x : V) (hn : g.nodes.Nodup) :
    x ∈ g.dfs s ↔ x ∈ g.bfs s :=
  (g.dfs_iff_reachable s x hn).trans (g.bfs_iff_reachable s x hn).symm

example (vs : List V) (es chosen : List (Cut.Arc V)) (b : V → Bool) (e : Cut.Arc V)
    (h : Cut.Promising vs es chosen) (respects : ∀ a ∈ chosen, Cut.crosses b a = false)
    (he : e ∈ es) (hx : e.1 ∈ vs) (hy : e.2.1 ∈ vs) (hb : Cut.crosses b e = true)
    (hmin : ∀ a ∈ es, Cut.crosses b a = true → e.2.2 ≤ a.2.2) :
    Cut.Promising vs es (e :: chosen) :=
  Cut.safe_edge b h respects he hx hy hb hmin

example : ¬ ∀ g : Graph Nat Int, g.directed = false → propertyAE g = true := by
  intro h
  have contra := h loopGraph rfl
  rw [singleton_loop_counterexample.2.2.2.2.2] at contra
  contradiction

variable [Ord V] [Ord W]

example (g : Graph V W) (k p : List (Entry V W))
    (hk : g.kruskal = some k) (hp : g.prim = some p) : k.length = p.length :=
  (g.kruskal_size _ hk).trans (g.prim_size _ hp).symm

#print axioms Topic22.Graph.mem_edges
#print axioms Topic22.Graph.weight_none
#print axioms Topic22.Graph.hasEdge_iff
#print axioms Topic22.mirrors_mem
#print axioms Topic22.mem_rowOf
#print axioms Topic22.idxOf_at
#print axioms Topic22.AdjacencyVector.row_create
#print axioms Topic22.AdjacencyVector.directed_edges
#print axioms Topic22.AdjacencyVector.undirected_edges
#print axioms Topic22.AdjacencyMatrix.weight_create
#print axioms Topic22.AdjacencyMatrix.mem_edges
#print axioms Topic22.Graph.mem_schedule
#print axioms Topic22.Graph.visitRev_eq
#print axioms Topic22.Graph.dfsAcc_eq_dfs
#print axioms Topic22.Graph.bfs_eq_visit
#print axioms Topic22.Graph.mem_fresh
#print axioms Topic22.Graph.visit_subset
#print axioms Topic22.Graph.visit_nodup
#print axioms Topic22.Graph.visit_reachable
#print axioms Topic22.Graph.visit_closed
#print axioms Topic22.Graph.visit_iff_reachable
#print axioms Topic22.Graph.dfs_iff_reachable
#print axioms Topic22.Graph.bfs_iff_reachable
#print axioms Topic22.Cut.crosses_xor
#print axioms Topic22.Cut.witness
#print axioms Topic22.Cut.combine
#print axioms Topic22.Cut.exchange
#print axioms Topic22.Cut.cost_erase
#print axioms Topic22.Cut.safe_edge
#print axioms Topic22.Graph.kruskalAux_size
#print axioms Topic22.Graph.kruskal_size
#print axioms Topic22.Graph.primAux_size
#print axioms Topic22.Graph.prim_size
#print axioms Topic22.generate_loop_free
#print axioms Topic22.singleton_loop_counterexample
