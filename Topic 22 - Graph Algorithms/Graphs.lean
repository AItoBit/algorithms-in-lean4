import Init

/-!
# Topic 22 · Graph algorithms

Based on José A. Alonso Jiménez's lecture notes.
https://jaalonso.github.io/materias/PFconHaskell/temas/tema-22.html

An edge is (source, destination, weight). An MST entry is (weight, source,
destination). The algorithms share a read-only row interface. Missing weights
and failed spanning-tree searches have explicit Option results.
-/

set_option autoImplicit false

namespace Topic22

variable {V W : Type}

inductive Orientation where
  | directed
  | undirected
  deriving DecidableEq, Repr

abbrev Edge (V W : Type) := V × V × W
abbrev Entry (V W : Type) := W × V × V

/-- Supply vertices in their desired enumeration order, without duplicates. -/
structure Graph (V W : Type) where
  orientation : Orientation
  nodes : List V
  row : V → List (V × W)

def interval (l u : Nat) := List.range' l (u + 1 - l)

namespace Graph

def directed (g : Graph V W) : Bool := decide (g.orientation = .directed)
def adjacent (g : Graph V W) (x : V) : List V := (g.row x).map Prod.fst
def edges (g : Graph V W) : List (Edge V W) :=
  g.nodes.flatMap fun x => (g.row x).map (fun p => (x,p))

theorem mem_edges (g : Graph V W) (x y : V) (w : W) :
    (x,y,w) ∈ g.edges ↔ x ∈ g.nodes ∧ (y,w) ∈ g.row x := by
  simp [edges]

variable [DecidableEq V]

def weight? (g : Graph V W) (x y : V) := (g.row x).lookup y
def hasEdge (g : Graph V W) (x y : V) := decide (y ∈ g.adjacent x)

theorem weight_none (g : Graph V W) (x y : V) :
    g.weight? x y = none ↔ y ∉ g.adjacent x := by
  simp [weight?, adjacent, List.lookup_eq_none_iff]
  constructor
  · exact fun h w hw => h y w hw rfl
  · rintro h a b hab rfl
    exact h b hab

theorem hasEdge_iff (g : Graph V W) (x y : V) :
    g.hasEdge x y = true ↔ ∃ w, g.weight? x y = some w := by
  cases h : g.weight? x y with
  | none => simp [hasEdge, (g.weight_none _ _).mp h]
  | some w =>
    have : y ∈ g.adjacent x := by
      by_cases hn : y ∈ g.adjacent x
      · exact hn
      rw [(g.weight_none _ _).mpr hn] at h
      contradiction
    simp [hasEdge, this]

end Graph

/-! ## 1.3–1.4. Adjacency vectors and matrices -/

variable [DecidableEq V]

/-- Add just the missing orientation of each non-loop edge. -/
def mirrors (o : Orientation) (es : List (Edge V W)) : List (Edge V W) :=
  match o with
  | .directed => []
  | .undirected => es.filterMap fun (x,y,w) => if x = y then none else some (y,x,w)

theorem mirrors_mem (es : List (Edge V W)) (x y : V) (w : W) :
    (x,y,w) ∈ mirrors .undirected es ↔ (y,x,w) ∈ es ∧ x ≠ y := by
  simp only [mirrors, List.mem_filterMap]
  constructor
  · rintro ⟨⟨a,b,c⟩, h, hh⟩
    split at hh
    · contradiction
    · cases hh
      exact ⟨h, Ne.symm ‹_›⟩
  · rintro ⟨h, hn⟩
    exact ⟨(y,x,w), h, if_neg (Ne.symm hn)⟩

def rowOf (es : List (Edge V W)) (x : V) : List (V × W) :=
  es.filterMap fun p => if p.1 = x then some p.2 else none

theorem mem_rowOf (es : List (Edge V W)) (x y : V) (w : W) :
    (y,w) ∈ rowOf es x ↔ (x,y,w) ∈ es := by
  simp only [rowOf, List.mem_filterMap]
  constructor
  · rintro ⟨⟨a,b,c⟩, h, hh⟩
    split at hh
    · cases hh
      cases (show a = x from ‹_›)
      exact h
    · contradiction
  · exact fun h => ⟨(x,y,w), h, if_pos rfl⟩

theorem idxOf_at {vs : List V} {x : V} (hx : x ∈ vs) : vs[vs.idxOf x]? = some x := by
  induction vs with
  | nil => contradiction
  | cons y ys ih =>
    by_cases h : y = x
    · subst y; simp
    · simpa [List.idxOf_cons, beq_eq_false_iff_ne.mpr h] using ih ((List.mem_cons.mp hx).resolve_left (Ne.symm h))

structure AdjacencyVector (V W : Type) where
  orientation : Orientation
  nodes : List V
  rows : Array (List (V × W))
  deriving Repr

namespace AdjacencyVector

def create (o : Orientation) (vs : List V) (es : List (Edge V W)) : AdjacencyVector V W :=
  ⟨o, vs, (vs.map (rowOf (mirrors o es ++ es))).toArray⟩

def view (a : AdjacencyVector V W) : Graph V W :=
  ⟨a.orientation, a.nodes, fun x => a.rows[a.nodes.idxOf x]?.getD []⟩

theorem row_create (o : Orientation) (vs : List V) (es : List (Edge V W))
    {x : V} (hx : x ∈ vs) :
    (create o vs es).view.row x = rowOf (mirrors o es ++ es) x := by
  simp [create, view, List.getElem?_map, idxOf_at hx]

theorem directed_edges (vs : List V) (es : List (Edge V W)) (x y : V) (w : W) :
    (x,y,w) ∈ (create .directed vs es).view.edges ↔ x ∈ vs ∧ (x,y,w) ∈ es := by
  rw [Graph.mem_edges]
  apply and_congr_right
  intro hx
  rw [row_create _ vs es hx, mem_rowOf]
  rfl

theorem undirected_edges (vs : List V) (es : List (Edge V W)) (x y : V) (w : W) :
    (x,y,w) ∈ (create .undirected vs es).view.edges ↔
      x ∈ vs ∧ ((x,y,w) ∈ es ∨ (y,x,w) ∈ es) := by
  rw [Graph.mem_edges]
  apply and_congr_right
  intro hx
  rw [row_create _ vs es hx, mem_rowOf, List.mem_append, mirrors_mem]
  by_cases h : x = y
  · subst y; simp
  · simp [h, or_comm]

end AdjacencyVector

structure AdjacencyMatrix (V W : Type) where
  orientation : Orientation
  nodes : List V
  cells : Array (Array (Option W))
  deriving Repr

namespace AdjacencyMatrix

/-- Each cell holds at most one weight. Later assignments overwrite earlier ones. -/
def create (o : Orientation) (vs : List V) (es : List (Edge V W)) : AdjacencyMatrix V W :=
  let assignments := (es ++ mirrors o es).reverse
  let row := fun x =>
    let pairs := rowOf assignments x
    (vs.map (fun y => pairs.lookup y)).toArray
  ⟨o, vs, (vs.map row).toArray⟩

def weight? (a : AdjacencyMatrix V W) (x y : V) : Option W := do
  let r ← a.cells[a.nodes.idxOf x]?
  (r[a.nodes.idxOf y]?).join

def view (a : AdjacencyMatrix V W) : Graph V W :=
  ⟨a.orientation, a.nodes, fun x =>
      a.nodes.filterMap fun y => (a.weight? x y).map (fun w => (y,w))⟩

theorem weight_create (o : Orientation) (vs : List V) (es : List (Edge V W))
    {x y : V} (hx : x ∈ vs) (hy : y ∈ vs) :
    (create o vs es).weight? x y = (rowOf (es ++ mirrors o es).reverse x).lookup y := by
  simp [create, weight?, List.getElem?_map, idxOf_at hx, idxOf_at hy]

theorem mem_edges (a : AdjacencyMatrix V W) (x y : V) (w : W) :
    (x,y,w) ∈ a.view.edges ↔ x ∈ a.nodes ∧ y ∈ a.nodes ∧ a.weight? x y = some w := by
  simp [Graph.mem_edges, view, List.mem_filterMap]

end AdjacencyMatrix

/-! ## 2. Depth-first and breadth-first traversal

Filter already visited vertices out of the work list before each step. Each
step then visits a new vertex, so the vertex count suffices even with cycles,
loops and repeated edges. Vertices outside the enumeration are ignored.
-/

namespace Graph

inductive Strategy where
  | depth
  | breadth

def schedule (mode : Strategy) (neighbors todo : List V) : List V :=
  match mode with
  | .depth => neighbors ++ todo
  | .breadth => todo ++ neighbors

omit [DecidableEq V] in
theorem mem_schedule (mode : Strategy) (neighbors todo : List V) (x : V) :
    x ∈ schedule mode neighbors todo ↔ x ∈ neighbors ∨ x ∈ todo := by
  cases mode <;> simp [schedule, or_comm]

def fresh (unseen todo : List V) := todo.filter fun x => decide (x ∈ unseen)

/-- The direct traversal emits vertices in visitation order. -/
def visit (g : Graph V W) (mode : Strategy) : Nat → List V → List V → List V
  | 0, _, _ => []
  | n+1, unseen, todo =>
    match fresh unseen todo with
    | [] => []
    | x :: rest =>
      x :: visit g mode n (unseen.erase x) (schedule mode (g.adjacent x) rest)

/-- The accumulator traversal stores visited vertices in reverse order. -/
def visitRev (g : Graph V W) (mode : Strategy) :
    Nat → List V → List V → List V → List V
  | 0, _, _, acc => acc
  | n+1, unseen, todo, acc =>
    match fresh unseen todo with
    | [] => acc
    | x :: rest =>
      visitRev g mode n (unseen.erase x) (schedule mode (g.adjacent x) rest) (x :: acc)

def dfs (g : Graph V W) (s : V) := g.visit .depth g.nodes.length g.nodes [s]
def dfsAcc (g : Graph V W) (s : V) :=
  (g.visitRev .depth g.nodes.length g.nodes [s] []).reverse
def bfs (g : Graph V W) (s : V) :=
  (g.visitRev .breadth g.nodes.length g.nodes [s] []).reverse

def connected (g : Graph V W) : Bool :=
  match g.nodes with
  | [] => false
  | x :: _ => (g.bfs x).length == g.nodes.length

theorem visitRev_eq (g : Graph V W) (m : Strategy) (n : Nat) (u t a : List V) :
    g.visitRev m n u t a = (g.visit m n u t).reverse ++ a := by
  induction n generalizing u t a with
  | zero => rfl
  | succ n ih =>
    rw [visitRev, visit]
    split
    · rfl
    · rw [ih, List.reverse_cons, List.append_assoc]
      rfl

theorem dfsAcc_eq_dfs (g : Graph V W) (s : V) : g.dfsAcc s = g.dfs s := by
  simp [dfs, dfsAcc, visitRev_eq]

theorem bfs_eq_visit (g : Graph V W) (s : V) :
    g.bfs s = g.visit .breadth g.nodes.length g.nodes [s] := by
  simp [bfs, visitRev_eq]

theorem mem_fresh (x : V) (u t : List V) :
    x ∈ fresh u t ↔ x ∈ t ∧ x ∈ u := by simp [fresh]

theorem visit_subset (g : Graph V W) (m : Strategy) (n : Nat) (u t : List V) :
    g.visit m n u t ⊆ u := by
  induction n generalizing u t with
  | zero => exact List.nil_subset _
  | succ n ih =>
    rw [visit]
    split
    · exact List.nil_subset _
    · next x rest hx =>
      have h := (mem_fresh x u t).mp (hx.symm ▸ List.mem_cons_self (a := x) (l := rest))
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact h.2
      · exact List.mem_of_mem_erase (ih _ _ hy)

theorem visit_nodup (g : Graph V W) (m : Strategy) (n : Nat) (u t : List V)
    (hu : u.Nodup) : (g.visit m n u t).Nodup := by
  induction n generalizing u t with
  | zero => exact List.nodup_nil
  | succ n ih =>
    rw [visit]
    split
    · exact List.nodup_nil
    · next x rest hx =>
      apply List.nodup_cons.mpr
      refine ⟨?_, ih _ _ (hu.erase x)⟩
      intro h
      exact (hu.mem_erase_iff.mp (g.visit_subset _ _ _ _ h)).1 rfl

/-- Reachability inside the declared vertex set, including the zero-edge path. -/
inductive Reachable (g : Graph V W) (s : V) : V → Prop where
  | start : s ∈ g.nodes → Reachable g s s
  | step {x y : V} : Reachable g s x → y ∈ g.adjacent x → y ∈ g.nodes → Reachable g s y

theorem visit_reachable (g : Graph V W) (m : Strategy) (s : V) (n : Nat) (u t : List V)
    (hu : u ⊆ g.nodes) (ht : ∀ y ∈ t, y ∈ u → g.Reachable s y) :
    ∀ y ∈ g.visit m n u t, g.Reachable s y := by
  induction n generalizing u t with
  | zero => simp [visit]
  | succ n ih =>
    rw [visit]
    split
    · simp
    · next x rest hx =>
      have head : x ∈ fresh u t := by rw [hx]; exact .head _
      obtain ⟨hxt, hxu⟩ := (mem_fresh x u t).mp head
      have reach := ht x hxt hxu
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact reach
      refine ih _ _ (fun _ hz => hu (List.mem_of_mem_erase hz)) ?_ y hy
      intro z hz hzu
      have hz' := List.mem_of_mem_erase hzu
      rcases (mem_schedule _ _ _ _).mp hz with ha | hr
      · exact .step reach ha (hu hz')
      · have : z ∈ fresh u t := by rw [hx]; exact .tail _ hr
        exact ht z ((mem_fresh _ _ _).mp this).1 hz'

/-- The returned set contains every pending vertex and is closed under
edges whose endpoint is still available at the start of this call. -/
theorem visit_closed (g : Graph V W) (m : Strategy) (n : Nat) (u t : List V)
    (hu : u.Nodup) (bound : u.length ≤ n) :
    (∀ y ∈ t, y ∈ u → y ∈ g.visit m n u t) ∧
    (∀ x ∈ g.visit m n u t, ∀ y ∈ g.adjacent x, y ∈ u → y ∈ g.visit m n u t) := by
  induction n generalizing u t with
  | zero =>
    have : u = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero bound)
    simp [this, visit]
  | succ n ih =>
    rw [visit]
    split
    · next he =>
      refine ⟨?_, by simp⟩
      intro y hyt hyu
      have hy := (mem_fresh y u t).mpr ⟨hyt, hyu⟩
      rw [he] at hy
      contradiction
    · next x rest hx =>
      have head : x ∈ fresh u t := by rw [hx]; exact .head _
      have hxu := ((mem_fresh x u t).mp head).2
      have hlen : (u.erase x).length ≤ n := by
        rw [List.length_erase_of_mem hxu]; omega
      obtain ⟨pending, closed⟩ := ih _ (schedule m (g.adjacent x) rest) (hu.erase x) hlen
      constructor
      · intro y hyt hyu
        by_cases hy : y = x
        · subst y; exact .head _
        · have hf := (mem_fresh y u t).mpr ⟨hyt, hyu⟩
          rw [hx] at hf
          exact .tail _ (pending y ((mem_schedule _ _ _ _).mpr
            (.inr ((List.mem_cons.mp hf).resolve_left hy))) (hu.mem_erase_iff.mpr ⟨hy, hyu⟩))
      · intro z hz y hyz hyu
        by_cases hy : y = x
        · subst y; exact .head _
        · have h' := hu.mem_erase_iff.mpr ⟨hy, hyu⟩
          rcases List.mem_cons.mp hz with rfl | hz
          · exact .tail _ (pending y ((mem_schedule _ _ _ _).mpr (.inl hyz)) h')
          · exact .tail _ (closed z hz y hyz h')

theorem visit_iff_reachable (g : Graph V W) (m : Strategy) (s x : V) (h : g.nodes.Nodup) :
    x ∈ g.visit m g.nodes.length g.nodes [s] ↔ g.Reachable s x := by
  constructor
  · apply g.visit_reachable m s _ _ _ (fun _ hz => hz) _ x
    intro y hy hy'
    cases List.mem_singleton.mp hy
    exact .start hy'
  · obtain ⟨pending, closed⟩ := g.visit_closed m _ _ [s] h (Nat.le_refl _)
    intro hx
    induction hx with
    | start hs => exact pending s (.head _) hs
    | step _ hedge hv ih => exact closed _ ih _ hedge hv

theorem dfs_iff_reachable (g : Graph V W) (s x : V) (h : g.nodes.Nodup) :
    x ∈ g.dfs s ↔ g.Reachable s x := g.visit_iff_reachable _ _ _ h

theorem bfs_iff_reachable (g : Graph V W) (s x : V) (h : g.nodes.Nodup) :
    x ∈ g.bfs s ↔ g.Reachable s x := by
  rw [bfs_eq_visit]
  exact g.visit_iff_reachable _ _ _ h

end Graph

/-! ## 3. Safe edges across a cut

For an undirected graph a tree is characterized by meeting every nontrivial
cut and having exactly |V| − 1 edges. We use Boolean cuts on the vertex
type and integer weights. No sign hypothesis on weights is needed.
-/

namespace Cut

abbrev Arc (V : Type) := Edge V Int

def crosses (b : V → Bool) (e : Arc V) : Bool := b e.1 ^^ b e.2.1

def spans (vs : List V) (tree : List (Arc V)) : Prop :=
  ∀ c : V → Bool, ∀ x ∈ vs, ∀ y ∈ vs, c x ≠ c y →
    ∃ f ∈ tree, crosses c f = true

def cost : List (Arc V) → Int
  | [] => 0
  | e :: es => e.2.2 + cost es

structure Tree (vs : List V) (es tree : List (Arc V)) : Prop where
  subset : tree ⊆ es
  nodup : tree.Nodup
  size : tree.length = vs.length - 1
  connected : spans vs tree

def Optimal (vs : List V) (es tree : List (Arc V)) : Prop :=
  Tree vs es tree ∧ ∀ t, Tree vs es t → cost tree ≤ cost t

def Promising (vs : List V) (es chosen : List (Arc V)) : Prop :=
  ∃ tree, Optimal vs es tree ∧ chosen ⊆ tree

omit [DecidableEq V] in
theorem crosses_xor (b c : V → Bool) (e : Arc V) :
    crosses (fun x => b x ^^ c x) e = (crosses b e ^^ crosses c e) := by
  simp only [crosses]
  cases b e.1 <;> cases b e.2.1 <;> cases c e.1 <;> cases c e.2.1 <;> rfl

/-- If replacing f by e disconnects the tree, there is a cut separating
only f among the tree edges and not separating the endpoints of e. -/
theorem witness {vs : List V} {t : List (Arc V)} {e f : Arc V}
    (ht : spans vs t) (bad : ¬ spans vs (e :: t.erase f)) :
    ∃ c : V → Bool, crosses c e = false ∧
      ∀ a ∈ t, crosses c a = decide (a = f) := by
  classical
  unfold spans at bad
  simp only [Classical.not_forall, not_exists, not_and] at bad
  obtain ⟨c,x,hx,y,hy,hxy,fail⟩ := bad
  obtain ⟨a,ha,ca⟩ := ht c x hx y hy hxy
  have off : ∀ z ∈ t, z ≠ f → crosses c z = false := by
    intro z hz hne
    exact Bool.eq_false_iff.mpr (fail z (.tail _ ((List.mem_erase_of_ne hne).mpr hz)))
  have haf : a = f := by
    by_cases h : a = f
    · exact h
    · rw [off a ha h] at ca
      contradiction
  subst a
  refine ⟨c, Bool.eq_false_iff.mpr (fail e (.head _)), ?_⟩
  intro z hz
  by_cases h : z = f
  · subst z; simp [ca]
  · simp [off z hz h, h]

/-- Combine the separating cuts by symmetric difference. Each bad edge
contributes a single bit to the crossing pattern on the tree. -/
theorem combine {t : List (Arc V)} {e : Arc V} (b : V → Bool)
    (bad : ∀ f ∈ t, crosses b f = true →
      ∃ c : V → Bool, crosses c e = false ∧ ∀ a ∈ t, crosses c a = decide (a = f))
    (xs : List (Arc V)) (hn : xs.Nodup) (hs : xs ⊆ t) :
    ∃ d : V → Bool, crosses d e = false ∧
      ∀ a ∈ t, crosses d a = if a ∈ xs then crosses b a else false := by
  induction xs with
  | nil => exact ⟨fun _ => false, rfl, fun a _ => by simp [crosses]⟩
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hn
    obtain ⟨d,de,da⟩ := ih hxs (fun _ hz => hs (.tail _ hz))
    cases h : crosses b x with
    | false =>
      refine ⟨d, de, ?_⟩
      intro a ha
      rw [da a ha]
      by_cases he : a = x
      · subst a; simp [h]
      · simp [he]
    | true =>
      obtain ⟨c,ce,ca⟩ := bad x (hs (.head _)) h
      refine ⟨fun v => d v ^^ c v, by rw [crosses_xor, de, ce]; rfl, ?_⟩
      intro a ha
      rw [crosses_xor, da a ha, ca a ha]
      by_cases he : a = x
      · subst a; simp [h,hx]
      · simp [he]

/-- Some tree edge across the cut can be exchanged for e. Otherwise
combine all witnesses and XOR with b. The result separates the ends of e
without crossing any tree edge, contradicting connectivity. -/
theorem exchange {vs : List V} {t : List (Arc V)} {e : Arc V}
    (ht : spans vs t) (hn : t.Nodup) (b : V → Bool)
    (hx : e.1 ∈ vs) (hy : e.2.1 ∈ vs) (he : crosses b e = true) :
    ∃ f ∈ t, crosses b f = true ∧ spans vs (e :: t.erase f) := by
  classical
  apply Classical.byContradiction
  intro h
  have bad : ∀ f ∈ t, crosses b f = true → ¬ spans vs (e :: t.erase f) :=
    fun f hf hb ok => h ⟨f, hf, hb, ok⟩
  obtain ⟨d,de,da⟩ := combine (e := e) b
    (fun f hf hb => witness ht (bad f hf hb)) t hn (fun _ hz => hz)
  let c := fun x => b x ^^ d x
  have hc : crosses c e = true := by
    unfold c
    rw [crosses_xor, he, de]
    rfl
  have hne : c e.1 ≠ c e.2.1 := by
    intro hsame
    simp [crosses, hsame] at hc
  obtain ⟨f,hf,hcf⟩ := ht c _ hx _ hy hne
  unfold c at hcf
  simp [crosses_xor, da f hf, hf] at hcf

theorem cost_erase (t : List (Arc V)) (f : Arc V) (hf : f ∈ t) :
    cost t = f.2.2 + cost (t.erase f) := by
  induction t with
  | nil => contradiction
  | cons x xs ih =>
    by_cases hx : x = f
    · subst x; rw [List.erase_cons_head, cost]
    · rw [List.erase_cons_tail (by simpa using hx), cost, cost,
        ih ((List.mem_cons.mp hf).resolve_left (Ne.symm hx))]
      omega

/-- The cut theorem of §3. Every previously chosen edge is retained. -/
theorem safe_edge {vs : List V} {es chosen : List (Arc V)} {e : Arc V} (b : V → Bool)
    (promising : Promising vs es chosen) (respects : ∀ f ∈ chosen, crosses b f = false)
    (inGraph : e ∈ es) (hx : e.1 ∈ vs) (hy : e.2.1 ∈ vs)
    (he : crosses b e = true)
    (least : ∀ f ∈ es, crosses b f = true → e.2.2 ≤ f.2.2) :
    Promising vs es (e :: chosen) := by
  obtain ⟨t, ⟨tree, opt⟩, sub⟩ := promising
  by_cases h : e ∈ t
  · exact ⟨t, ⟨tree,opt⟩, List.cons_subset.mpr ⟨h,sub⟩⟩
  obtain ⟨f,hf,hbf,conn⟩ := exchange tree.connected tree.nodup b hx hy he
  have newTree : Tree vs es (e :: t.erase f) := by
    refine ⟨List.cons_subset.mpr ⟨inGraph, fun _ hz => tree.subset (List.mem_of_mem_erase hz)⟩,
      List.nodup_cons.mpr ⟨fun hz => h (List.mem_of_mem_erase hz), tree.nodup.erase f⟩, ?_, conn⟩
    rw [List.length_cons, List.length_erase_of_mem hf, ← tree.size]
    have := List.length_pos_of_mem hf
    omega
  have lower : cost (e :: t.erase f) ≤ cost t := by
    rw [cost, cost_erase t f hf]
    exact Int.add_le_add_right (least f (tree.subset hf) hbf) _
  refine ⟨_, ⟨newTree, fun r hr => Int.le_trans lower (opt r hr)⟩, ?_⟩
  intro a ha
  rcases List.mem_cons.mp ha with rfl | ha
  · exact .head _
  · have ne : a ≠ f := by
      intro eq
      subst a
      rw [respects f ha] at hbf
      contradiction
    exact .tail _ ((List.mem_erase_of_ne ne).mpr (sub ha))

end Cut

/-! ## 3.1. Kruskal's algorithm

The initial parent map has singleton components. Updating all affected
labels maintains a flat dictionary on these inputs. Parent walks are
bounded to return none on missing keys or cycles in external dictionaries.
-/

abbrev Parents (V : Type) := List (V × V)

namespace Parents

def rootAux (d : Parents V) : Nat → V → Option V
  | 0, _ => none
  | n+1, x => do
    let y ← d.lookup x
    if y = x then some y else rootAux d n y

def root? (d : Parents V) (x : V) := rootAux d d.length x

variable [Ord V]

def modifyRoots (d : Parents V) (x old new : V) : Parents V :=
  d.map fun (k,v) =>
    if v = old ∨ (compare k x = .gt ∧ v = x) then (k,new) else (k,v)

def union? (d : Parents V) (x y : V) : Option (Bool × Parents V) := do
  let a ← d.root? x
  let b ← d.root? y
  if a = b then return (false,d)
  if compare b a == .lt then
    return (true, d.modifyRoots x (← d.lookup x) b)
  return (true, d.modifyRoots y (← d.lookup y) a)

end Parents

namespace Graph

variable [Ord V] [Ord W]

/-- Break weight ties by source, then destination, as in Haskell's sort. -/
def entryLE (a b : Entry V W) : Bool :=
  ((compare a.1 b.1).then ((compare a.2.1 b.2.1).then (compare a.2.2 b.2.2))) != .gt

def byWeight (g : Graph V W) : List (Entry V W) :=
  (g.edges.map fun (x,y,w) => (w,x,y)).mergeSort entryLE

def kruskalAux : List (Entry V W) → Parents V → List (Entry V W) → Nat →
    Option (List (Entry V W))
  | _, _, picked, 0 => some picked
  | [], _, _, _+1 => none
  | e :: es, d, picked, n+1 => do
    let (added,d') ← d.union? e.2.1 e.2.2
    if added then kruskalAux es d' (e :: picked) n
    else kruskalAux es d picked (n+1)

def kruskal (g : Graph V W) : Option (List (Entry V W)) :=
  if g.directed then none
  else kruskalAux g.byWeight (g.nodes.map fun v => (v,v)) [] (g.nodes.length - 1)

omit [Ord W] in
theorem kruskalAux_size (es : List (Entry V W)) (d : Parents V) (picked : List (Entry V W))
    (n : Nat) (tree : List (Entry V W)) (h : kruskalAux es d picked n = some tree) :
    tree.length = picked.length + n := by
  induction es generalizing d picked n with
  | nil => cases n <;> simp [kruskalAux] at h <;> subst tree <;> simp
  | cons e es ih =>
    cases n with
    | zero => simp [kruskalAux] at h; subst tree; simp
    | succ n =>
      cases hu : d.union? e.2.1 e.2.2 with
      | none => simp [kruskalAux, hu] at h
      | some result =>
        rcases result with ⟨_ | _, d'⟩ <;> simp [kruskalAux, hu] at h
        · exact ih _ _ _ h
        · rw [ih _ _ _ h, List.length_cons]
          omega

theorem kruskal_size (g : Graph V W) (tree : List (Entry V W))
    (h : g.kruskal = some tree) : tree.length = g.nodes.length - 1 := by
  unfold kruskal at h
  split at h
  · contradiction
  · simpa using kruskalAux_size _ _ _ _ _ h

/-! ## 3.2. Prim's algorithm -/

/-- The first qualifying entry in a sorted list is the cheapest outgoing edge. -/
def outgoing (placed remaining : List V) (e : Entry V W) : Bool :=
  decide (e.2.1 ∈ placed ∧ e.2.2 ∈ remaining)

def primAux (es : List (Entry V W)) :
    Nat → List V → List V → List (Entry V W) → Option (List (Entry V W))
  | 0, _, [], picked => some picked
  | 0, _, _ :: _, _ => none
  | n+1, placed, remaining, picked => do
    let e ← es.find? (outgoing placed remaining)
    let v := e.2.2
    primAux es n (v :: placed) (remaining.erase v) (e :: picked)

def prim (g : Graph V W) : Option (List (Entry V W)) :=
  if g.directed then none
  else match g.nodes with
  | [] => some []
  | v :: vs => primAux g.byWeight vs.length [v] vs []

omit [Ord V] [Ord W] in
theorem primAux_size (es : List (Entry V W)) (n : Nat) (placed remaining : List V)
    (picked tree : List (Entry V W)) (h : primAux es n placed remaining picked = some tree) :
    tree.length = picked.length + n := by
  induction n generalizing placed remaining picked with
  | zero => cases remaining <;> simp [primAux] at h <;> subst tree <;> simp
  | succ n ih =>
    cases hn : es.find? (outgoing placed remaining) with
    | none => simp [primAux, hn] at h
    | some e =>
      simp [primAux, hn] at h
      rw [ih _ _ _ h, List.length_cons]
      omega

theorem prim_size (g : Graph V W) (tree : List (Entry V W)) (h : g.prim = some tree) :
    tree.length = g.nodes.length - 1 := by
  unfold prim at h
  split at h
  · contradiction
  · cases hn : g.nodes with
    | nil => simp [hn] at h; subst tree; simp
    | cons v vs =>
      rw [hn] at h
      simpa using primAux_size _ vs.length [v] vs [] _ h

end Graph

/-! ## 3.3. Generated graphs and the lecture's comparison property -/

def generate (n : Nat) (weights : List Int) : Graph Nat Int :=
  let vs := interval 1 n
  let pairs := vs.flatMap fun x => (vs.filter (fun y => x < y)).map (fun y => (x,y))
  let es := (pairs.zip weights).filterMap fun ((x,y),w) =>
    if w > 0 then some (x,y,w) else none
  (AdjacencyVector.create .undirected vs es).view

theorem generate_loop_free (n : Nat) (weights : List Int) (x : Nat) (w : Int) :
    (x,x,w) ∉ (generate n weights).edges := by
  unfold generate
  simp only [AdjacencyVector.undirected_edges, or_self, List.mem_filterMap]
  rintro ⟨_, ⟨⟨a,b⟩,p⟩, hin, he⟩
  split at he
  · cases he
    have := List.of_mem_zip hin
    simp at this
  · contradiction

def treeNodes (t : List (Entry Nat Int)) : List Nat :=
  ((t.flatMap fun e => [e.2.1,e.2.2]).eraseDups).mergeSort

def treeWeight (t : List (Entry Nat Int)) : Int := (t.map Prod.fst).sum

/-- Check the exact implication from §3.3 on an undirected input. -/
def propertyAE (g : Graph Nat Int) : Bool :=
  if !g.edges.isEmpty && g.connected then
    match g.kruskal, g.prim with
    | some k, some p =>
      treeNodes k == g.nodes && treeNodes p == g.nodes && treeWeight k == treeWeight p
    | _, _ => false
  else true

/-- This input is excluded by the source generator's strict x < y. -/
def loopGraph : Graph Nat Int :=
  (AdjacencyVector.create .undirected [1] [(1,1,7)]).view

theorem singleton_loop_counterexample :
    loopGraph.directed = false ∧ loopGraph.edges ≠ [] ∧ loopGraph.connected = true ∧
    loopGraph.kruskal = some [] ∧ loopGraph.prim = some [] ∧ propertyAE loopGraph = false := by
  have hk : loopGraph.kruskal = some [] := by
    unfold Graph.kruskal
    rw [if_neg (by decide : ¬ loopGraph.directed = true)]
    change Graph.kruskalAux _ _ [] 0 = some []
    rw [Graph.kruskalAux]
  have hp : loopGraph.prim = some [] := rfl
  refine ⟨rfl, by decide, rfl, hk, hp, ?_⟩
  unfold propertyAE
  rw [hk, hp]
  rw [if_pos (by decide : (!loopGraph.edges.isEmpty && loopGraph.connected) = true)]
  change ((treeNodes [] == [1]) && (treeNodes [] == [1]) && (treeWeight [] == treeWeight [])) = false
  simp [treeNodes]

end Topic22
