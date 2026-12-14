import Init

/-!
# Topic 20 · The heap abstract data type

Based on José A. Alonso Jiménez's lecture notes.
https://jaalonso.github.io/materias/PFconHaskell/temas/tema-20.html

The raw tree exposes the order checker and the rank invariant separately.
The priority queue packages a tree with proofs of both invariants.
-/

set_option autoImplicit false

namespace Topic20

universe u

inductive Heap (α : Type u) where
  | empty
  | node (key : α) (rank : Nat) (left right : Heap α)
  deriving Repr, DecidableEq

namespace Heap

variable {α : Type u}

def rank : Heap α → Nat
  | .empty => 0
  | .node _ n _ _ => n

def minimum? : Heap α → Option α
  | .empty => none
  | .node x _ _ _ => some x

def isEmpty : Heap α → Bool
  | .empty => true
  | .node .. => false

def items : Heap α → List α
  | .empty => []
  | .node x _ l r => x :: (l.items ++ r.items)

/-- The equality used in the notes ignores tree shape and counts repetitions. -/
def Same (a b : Heap α) : Prop := a.items.Perm b.items

/-- Executable comparison by sorted traversal, as in the notes. -/
def same? [LE α] [DecidableLE α] [DecidableEq α] (a b : Heap α) : Bool :=
  decide (a.items.mergeSort = b.items.mergeSort)

theorem same_iff [LE α] [DecidableLE α] [Std.IsLinearOrder α] [DecidableEq α]
    (a b : Heap α) : a.same? b = true ↔ a.Same b := by
  let cmp := fun x y : α => decide (x ≤ y)
  have sorted (xs : List α) : (xs.mergeSort cmp).Pairwise (· ≤ ·) := by
    have tr : ∀ x y z, cmp x y = true → cmp y z = true → cmp x z = true :=
      fun _ _ _ h k => decide_eq_true (Std.le_trans (of_decide_eq_true h) (of_decide_eq_true k))
    have tot : ∀ x y, (cmp x y || cmp y x) = true := by
      intro x y
      apply Bool.or_eq_true_iff.mpr
      exact (Std.le_total (a := x) (b := y)).imp decide_eq_true decide_eq_true
    exact (List.sorted_mergeSort tr tot xs).imp (fun h => of_decide_eq_true h)
  have pa := List.mergeSort_perm a.items cmp
  have pb := List.mergeSort_perm b.items cmp
  change decide (a.items.mergeSort cmp = b.items.mergeSort cmp) = true ↔ a.items.Perm b.items
  constructor
  · intro h
    rw [of_decide_eq_true h] at pa
    exact pa.symm.trans pb
  · intro h
    exact decide_eq_true ((pa.trans (h.trans pb.symm)).eq_of_sorted
      (fun _ _ _ _ => Std.le_antisymm) (sorted _) (sorted _))

/-- The measured length of the right spine, independent of stored ranks. -/
def spine : Heap α → Nat
  | .empty => 0
  | .node _ _ _ r => r.spine + 1

def shortest : Heap α → Nat
  | .empty => 0
  | .node _ _ l r => min l.shortest r.shortest + 1

def Leftist : Heap α → Prop
  | .empty => True
  | .node _ n l r => r.rank ≤ l.rank ∧ n = r.rank + 1 ∧ l.Leftist ∧ r.Leftist

theorem rank_correct {m : Heap α} (ok : m.Leftist) :
    m.rank = m.shortest ∧ m.rank = m.spine := by
  induction m with
  | empty => exact ⟨rfl, rfl⟩
  | node x n l r il ir =>
    obtain ⟨hle, hn, hl, hr⟩ := ok
    change n = min l.shortest r.shortest + 1 ∧ n = r.spine + 1
    rw [← (il hl).1, ← (ir hr).1, Nat.min_eq_right hle, ← (ir hr).2]
    exact ⟨hn, hn⟩

/-- Swap the children if necessary to put the smaller rank on the right. -/
def make (x : α) (a b : Heap α) : Heap α :=
  if b.rank ≤ a.rank then node x (b.rank + 1) a b else node x (a.rank + 1) b a

def singleton (x : α) : Heap α := node x 1 empty empty

theorem leftist_make (x : α) {a b : Heap α} (ha : a.Leftist) (hb : b.Leftist) :
    (make x a b).Leftist := by
  unfold make
  split
  · exact ⟨by assumption, rfl, ha, hb⟩
  · exact ⟨by omega, rfl, hb, ha⟩

theorem items_make (x : α) (a b : Heap α) :
    (make x a b).items.Perm (x :: (a.items ++ b.items)) := by
  unfold make
  split
  · exact .refl _
  · exact List.perm_append_comm.cons x

@[simp] theorem minimum_make (x : α) (a b : Heap α) :
    (make x a b).minimum? = some x := by unfold make; split <;> rfl

@[simp] theorem isEmpty_empty : isEmpty (empty : Heap α) = true := rfl
@[simp] theorem minimum_empty : minimum? (empty : Heap α) = none := rfl

variable [LE α] [DecidableLE α]

/-- Test the order at a single edge. The empty child imposes no constraint. -/
def lowerBound (x : α) : Heap α → Bool
  | .empty => true
  | .node y _ _ _ => decide (x ≤ y)

/-- The lecture's validity test checks every edge and ignores rank metadata. -/
def valid : Heap α → Bool
  | .empty => true
  | .node x _ l r => lowerBound x l && lowerBound x r && l.valid && r.valid

theorem valid_node {x : α} {n : Nat} {l r : Heap α} :
    (node x n l r).valid = true ↔
      lowerBound x l = true ∧ lowerBound x r = true ∧ l.valid = true ∧ r.valid = true := by
  simp only [valid, Bool.and_eq_true_iff, and_assoc]

theorem valid_make {x : α} {a b : Heap α}
    (la : lowerBound x a = true) (lb : lowerBound x b = true)
    (ha : a.valid = true) (hb : b.valid = true) : (make x a b).valid = true := by
  unfold make
  split
  · exact valid_node.mpr ⟨la, lb, ha, hb⟩
  · exact valid_node.mpr ⟨lb, la, hb, ha⟩

/-- Each recursive call descends one right edge. Termination does not rely
on well-formed rank fields, even for trees constructed by hand. -/
def merge : Heap α → Heap α → Heap α
  | .empty, b => b
  | a@(.node ..), .empty => a
  | .node x i l r, .node y j s t =>
    if x ≤ y then make x l (merge r (.node y j s t)) else make y s (merge (.node x i l r) t)
termination_by a b => a.spine + b.spine
decreasing_by all_goals simp only [spine]; all_goals omega

def insert (x : α) (m : Heap α) : Heap α := merge (singleton x) m

/-- A total helper. Public removal uses rest? to signal an empty input. -/
def eraseMin : Heap α → Heap α
  | .empty => .empty
  | .node _ _ l r => merge l r

def rest? (m : Heap α) : Option (Heap α) :=
  if m.isEmpty then none else some m.eraseMin

def ofList (xs : List α) : Heap α := xs.foldr insert empty

@[simp] theorem rest_empty : rest? (empty : Heap α) = none := rfl
@[simp] theorem merge_empty_left (m : Heap α) : merge empty m = m := by rw [merge]
@[simp] theorem merge_empty_right (m : Heap α) : merge m empty = m := by
  cases m <;> rw [merge]

theorem leftist_merge {a b : Heap α} (ha : a.Leftist) (hb : b.Leftist) :
    (merge a b).Leftist := by
  induction a, b using merge.induct with
  | case1 => rw [merge_empty_left]; exact hb
  | case2 => rw [merge_empty_right]; exact ha
  | case3 x i l r y j s t h ih =>
    rw [merge, if_pos h]
    exact leftist_make _ ha.2.2.1 (ih ha.2.2.2 hb)
  | case4 x i l r y j s t h ih =>
    rw [merge, if_neg h]
    exact leftist_make _ hb.2.2.1 (ih ha hb.2.2.2)

theorem lowerBound_merge {z : α} {a b : Heap α}
    (ha : lowerBound z a = true) (hb : lowerBound z b = true) :
    lowerBound z (merge a b) = true := by
  cases a with
  | empty => rw [merge_empty_left]; exact hb
  | node x i l r =>
    cases b with
    | empty => rw [merge_empty_right]; exact ha
    | node y j s t =>
      rw [merge]
      split
      · unfold make; split <;> exact ha
      · unfold make; split <;> exact hb

/-- All occurrences survive a merge, even when roots coincide. -/
theorem items_merge (a b : Heap α) :
    (merge a b).items.Perm (a.items ++ b.items) := by
  induction a, b using merge.induct with
  | case1 => rw [merge_empty_left]; exact .refl _
  | case2 => rw [merge_empty_right]; simp only [items, List.append_nil, List.Perm.refl]
  | case3 x i l r y j s t h ih =>
    rw [merge, if_pos h]
    apply (items_make _ _ _).trans
    change List.Perm (_ :: _) (x :: ((l.items ++ r.items) ++ (node y j s t).items))
    rw [List.append_assoc]
    exact (ih.append_left l.items).cons x
  | case4 x i l r y j s t h ih =>
    rw [merge, if_neg h]
    apply (items_make _ _ _).trans
    apply List.Perm.trans _ List.perm_append_comm
    change List.Perm (_ :: _) (y :: ((s.items ++ t.items) ++ (node x i l r).items))
    rw [List.append_assoc]
    exact ((ih.trans List.perm_append_comm).append_left s.items).cons y

theorem items_insert (x : α) (m : Heap α) :
    (insert x m).items.Perm (x :: m.items) := items_merge (singleton x) m

theorem items_ofList (xs : List α) : (ofList xs).items.Perm xs := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact (items_insert x (ofList xs)).trans (ih.cons x)

theorem items_eraseMin {m : Heap α} {x : α} (h : m.minimum? = some x) :
    m.items.Perm (x :: m.eraseMin.items) := by
  cases m with
  | empty => contradiction
  | node y _ l r =>
    cases h
    exact (items_merge l r).symm.cons x

theorem insert_comm (x y : α) (m : Heap α) :
    Same (insert x (insert y m)) (insert y (insert x m)) := by
  have a := (items_insert x (insert y m)).trans ((items_insert y m).cons x)
  have b := (items_insert y (insert x m)).trans ((items_insert x m).cons y)
  exact (a.trans (.swap y x m.items)).trans b.symm

theorem leftist_insert (x : α) {m : Heap α} (ok : m.Leftist) : (insert x m).Leftist :=
  leftist_merge (a := singleton x) ⟨Nat.le_refl _, rfl, trivial, trivial⟩ ok

theorem leftist_ofList (xs : List α) : (ofList xs).Leftist := by
  induction xs with
  | nil => exact True.intro
  | cons x xs ih => exact leftist_insert x ih

theorem leftist_eraseMin {m : Heap α} (ok : m.Leftist) : m.eraseMin.Leftist := by
  cases m with
  | empty => exact True.intro
  | node _ _ l r => exact leftist_merge ok.2.2.1 ok.2.2.2

@[simp] theorem insert_empty (x : α) : insert x empty = singleton x :=
  merge_empty_right _

theorem insert_node (x y : α) (n : Nat) (l r : Heap α) :
    insert x (node y n l r) =
      if x ≤ y then make x empty (node y n l r) else make y l (insert x r) := by
  unfold insert singleton
  rw [merge, merge_empty_left]

@[simp] theorem isEmpty_insert (x : α) (m : Heap α) : (insert x m).isEmpty = false := by
  cases m with
  | empty => rw [insert_empty]; rfl
  | node y n l r =>
    rw [insert_node]
    split <;> unfold make <;> split <;> rfl

theorem minimum_insert_node (x y : α) (n : Nat) (l r : Heap α) :
    (insert x (node y n l r)).minimum? = if x ≤ y then some x else some y := by
  rw [insert_node]
  split <;> exact minimum_make _ _ _

theorem rest_insert (x : α) (m : Heap α) :
    (insert x m).rest? = some (insert x m).eraseMin := by
  rw [rest?, isEmpty_insert]; rfl

@[simp] theorem rest_insert_empty (x : α) : (insert x empty).rest? = some empty := by
  rw [rest_insert, insert_empty, singleton, eraseMin, merge_empty_left]

/-- At or below the old minimum, removing the new root restores the exact tree. -/
theorem rest_insert_le {x y : α} {m : Heap α} (hy : m.minimum? = some y)
    (h : x ≤ y) : (insert x m).rest? = some m := by
  cases m with
  | empty => contradiction
  | node z n l r =>
    cases hy
    rw [rest_insert, insert_node, if_pos h]
    unfold make
    split <;> rw [eraseMin] <;> simp only [merge_empty_left, merge_empty_right]

variable [Std.IsLinearOrder α]

theorem valid_merge {a b : Heap α} (ha : a.valid = true) (hb : b.valid = true) :
    (merge a b).valid = true := by
  induction a, b using merge.induct with
  | case1 => rw [merge_empty_left]; exact hb
  | case2 => rw [merge_empty_right]; exact ha
  | case3 x i l r y j s t h ih =>
    rw [merge, if_pos h]
    obtain ⟨hl, hr, vl, vr⟩ := valid_node.mp ha
    exact valid_make hl (lowerBound_merge hr (b := node y j s t) (decide_eq_true h))
      vl (ih vr hb)
  | case4 x i l r y j s t h ih =>
    rw [merge, if_neg h]
    obtain ⟨hs, ht, vs, vt⟩ := valid_node.mp hb
    have hyx : y ≤ x := Std.le_total.resolve_left h
    exact valid_make hs (lowerBound_merge (a := node x i l r) (decide_eq_true hyx) ht)
      vs (ih ha vt)

theorem valid_insert (x : α) {m : Heap α} (ok : m.valid = true) :
    (insert x m).valid = true := valid_merge (a := singleton x) rfl ok

theorem valid_ofList (xs : List α) : (ofList xs).valid = true := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact valid_insert x ih

theorem nonempty_ofList (x : α) (xs : List α) :
    (ofList (x :: xs)).valid = true ∧ (ofList (x :: xs)).isEmpty = false :=
  ⟨valid_ofList _, isEmpty_insert x (ofList xs)⟩

theorem valid_eraseMin {m : Heap α} (ok : m.valid = true) : m.eraseMin.valid = true := by
  cases m with
  | empty => rfl
  | node _ _ l r =>
    obtain ⟨_, _, vl, vr⟩ := valid_node.mp ok
    exact valid_merge vl vr

theorem valid_rest {m : Heap α} (ok : m.valid = true) (ne : m.isEmpty = false) :
    ∃ r, m.rest? = some r ∧ r.valid = true := by
  refine ⟨m.eraseMin, ?_, valid_eraseMin ok⟩
  rw [rest?, ne]; rfl

theorem lowerBound_all {m : Heap α} {x : α} (ok : m.valid = true)
    (bound : lowerBound x m = true) : ∀ y ∈ m.items, x ≤ y := by
  induction m generalizing x with
  | empty => intro y hy; contradiction
  | node z n l r il ir =>
    obtain ⟨hl, hr, vl, vr⟩ := valid_node.mp ok
    have hxz : x ≤ z := of_decide_eq_true bound
    intro y hy
    rw [items, List.mem_cons, List.mem_append] at hy
    rcases hy with rfl | hy | hy
    · exact hxz
    · exact Std.le_trans hxz (il vl hl y hy)
    · exact Std.le_trans hxz (ir vr hr y hy)

theorem minimum_is_least {m : Heap α} {x : α} (ok : m.valid = true)
    (hx : m.minimum? = some x) : x ∈ m.items ∧ ∀ y ∈ m.items, x ≤ y := by
  cases m with
  | empty => contradiction
  | node z n l r =>
    cases hx
    exact ⟨.head _, lowerBound_all ok (decide_eq_true (Std.IsPreorder.le_refl x))⟩

/-- If both minima exist, removal cannot decrease the minimum. -/
theorem minimum_le_next {m r : Heap α} {x y : α} (ok : m.valid = true)
    (hx : m.minimum? = some x) (hr : m.rest? = some r) (hy : r.minimum? = some y) :
    x ≤ y := by
  obtain ⟨_, least⟩ := minimum_is_least ok hx
  have h : m.eraseMin = r := by
    unfold rest? at hr
    split at hr
    · contradiction
    · exact Option.some.inj hr
  subst r
  have mem := (minimum_is_least (valid_eraseMin ok) hy).1
  exact least y ((items_eraseMin hx).mem_iff.mpr (.tail _ mem))

theorem minimum_insert_le (x : α) (m : Heap α) :
    ∃ z, (insert x m).minimum? = some z ∧ z ≤ x := by
  cases m with
  | empty => exact ⟨x, by rw [insert_empty]; rfl, Std.IsPreorder.le_refl x⟩
  | node y n l r =>
    rw [minimum_insert_node]
    split
    · exact ⟨x, rfl, Std.IsPreorder.le_refl x⟩
    · exact ⟨y, rfl, Std.le_total.resolve_left (by assumption)⟩

theorem minimum_insert_ge {x y : α} {m : Heap α} (hy : m.minimum? = some y)
    (h : y ≤ x) : (insert x m).minimum? = some y := by
  cases m with
  | empty => contradiction
  | node z n l r =>
    cases hy
    rw [minimum_insert_node]
    split
    · exact congrArg some (Std.le_antisymm (by assumption) h)
    · rfl

/-- Cancel the same minimum from two equal multisets. This handles ties too. -/
theorem eraseMin_insert_ge {x y : α} {m : Heap α} (hy : m.minimum? = some y)
    (h : y ≤ x) : Same (insert x m).eraseMin (insert x m.eraseMin) := by
  have p := (items_eraseMin (minimum_insert_ge hy h)).symm
  have a := (p.trans (items_insert x m)).trans ((items_eraseMin hy).cons x)
  have b := (a.trans (.swap y x m.eraseMin.items)).trans ((items_insert x m.eraseMin).symm.cons y)
  exact b.cons_inv

theorem rest_insert_gt [LT α] [Std.LawfulOrderLT α] {x y : α} {m : Heap α}
    (hy : m.minimum? = some y) (h : y < x) :
    ∃ r s, m.rest? = some r ∧ (insert x m).rest? = some s ∧ Same s (insert x r) := by
  refine ⟨m.eraseMin, (insert x m).eraseMin, ?_, rest_insert x m,
    eraseMin_insert_ge hy (Std.lt_iff_le_and_not_ge.mp h).1⟩
  cases m with
  | empty => contradiction
  | node => rfl

end Heap

/-! ## 4. Heap-backed priority queues

Every queue carries the invariants that the Haskell module hides behind its
export list. Two queues agree when their heaps have the same elements,
including repetitions.
-/

structure PriorityQueue (α : Type u) [LE α] [DecidableLE α] where
  heap : Heap α
  ordered : heap.valid = true
  ranked : heap.Leftist
  deriving Repr

namespace PriorityQueue

variable {α : Type u} [LE α] [DecidableLE α]

def empty : PriorityQueue α := ⟨.empty, rfl, True.intro⟩
def isEmpty (q : PriorityQueue α) : Bool := q.heap.isEmpty
def first? (q : PriorityQueue α) : Option α := q.heap.minimum?
def valid (q : PriorityQueue α) : Bool := q.heap.valid
def Same (p q : PriorityQueue α) : Prop := p.heap.Same q.heap
def same? [DecidableEq α] (p q : PriorityQueue α) : Bool := p.heap.same? q.heap

theorem same_iff [Std.IsLinearOrder α] [DecidableEq α] (p q : PriorityQueue α) :
    p.same? q = true ↔ p.Same q := Heap.same_iff _ _

theorem valid_all (q : PriorityQueue α) : q.valid = true := q.ordered
@[simp] theorem isEmpty_empty : isEmpty (empty : PriorityQueue α) = true := rfl
@[simp] theorem first_empty : first? (empty : PriorityQueue α) = none := rfl

variable [Std.IsLinearOrder α]

def insert (x : α) (q : PriorityQueue α) : PriorityQueue α :=
  ⟨q.heap.insert x, Heap.valid_insert x q.ordered, Heap.leftist_insert x q.ranked⟩

def eraseMin (q : PriorityQueue α) : PriorityQueue α :=
  ⟨q.heap.eraseMin, Heap.valid_eraseMin q.ordered, Heap.leftist_eraseMin q.ranked⟩

def rest? (q : PriorityQueue α) : Option (PriorityQueue α) :=
  if q.isEmpty then none else some q.eraseMin

def ofList (xs : List α) : PriorityQueue α := xs.foldr insert empty

theorem heap_ofList (xs : List α) : (ofList xs).heap = Heap.ofList xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (Heap.insert x) ih

theorem valid_ofList (xs : List α) : (ofList xs).valid = true := valid_all _

theorem insert_comm (x y : α) (q : PriorityQueue α) :
    Same (insert x (insert y q)) (insert y (insert x q)) := Heap.insert_comm x y q.heap

@[simp] theorem isEmpty_insert (x : α) (q : PriorityQueue α) :
    (insert x q).isEmpty = false := Heap.isEmpty_insert x _

@[simp] theorem first_insert_empty (x : α) : first? (insert x empty) = some x := by
  change (Heap.insert x .empty).minimum? = some x
  rw [Heap.insert_empty]; rfl

theorem first_insert {x y : α} (h : x ≤ y) (q : PriorityQueue α) :
    first? (insert y (insert x q)) = first? (insert x q) := by
  obtain ⟨z, hz, hzx⟩ := Heap.minimum_insert_le x q.heap
  exact (Heap.minimum_insert_ge hz (Std.le_trans hzx h)).trans hz.symm

@[simp] theorem rest_empty : rest? (empty : PriorityQueue α) = none := rfl

theorem rest_insert_some (x : α) (q : PriorityQueue α) :
    (insert x q).rest? = some (insert x q).eraseMin := by
  rw [rest?, isEmpty_insert]; rfl

@[simp] theorem rest_insert_empty (x : α) : rest? (insert x empty) = some empty := by
  rw [rest_insert_some]
  apply congrArg some
  have he : (insert x empty).eraseMin.heap = (empty : PriorityQueue α).heap := by
    change (Heap.insert x .empty).eraseMin = .empty
    rw [Heap.insert_empty, Heap.singleton, Heap.eraseMin, Heap.merge_empty_left]
  generalize (insert x empty).eraseMin = p at *
  cases p
  cases he
  rfl

theorem rest_insert {x y : α} (h : x ≤ y) (q : PriorityQueue α) :
    ∃ r s, (insert x q).rest? = some r ∧ (insert y (insert x q)).rest? = some s ∧
      Same s (insert y r) := by
  obtain ⟨z, hz, hzx⟩ := Heap.minimum_insert_le x q.heap
  exact ⟨_, _, rest_insert_some x q, rest_insert_some y (insert x q),
    Heap.eraseMin_insert_ge hz (Std.le_trans hzx h)⟩

end PriorityQueue
end Topic20
