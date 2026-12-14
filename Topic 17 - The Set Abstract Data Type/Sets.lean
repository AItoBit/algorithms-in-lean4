import Init

/-!
# Topic 17 · The set abstract data type

Based on José A. Alonso Jiménez's lecture notes (12 July 2025).
https://jaalonso.github.io/materias/PFconHaskell/temas/tema-17.html

The three representations have different observable list orders. The two
unordered implementations compare by mutual inclusion. Only the strictly
increasing representation can compare the stored lists directly.
-/

set_option autoImplicit false

namespace Topic17

universe u v
variable {α : Type u} {S : Type v}

/-! ## 1. Interface, executable equality and the eight laws -/

structure SetOps (α : Type u) (S : Type v) where
  empty : S
  insert : α → S → S
  erase : α → S → S
  contains : α → S → Bool
  isEmpty : S → Bool
  equal : S → S → Bool

/-- Generate a set by inserting from right to left as in §3.2. -/
def SetOps.ofList (o : SetOps α S) (xs : List α) : S := xs.foldr o.insert o.empty

structure SetLaws [DecidableEq α] (o : SetOps α S) : Prop where
  insert_idem (x : α) (s : S) :
    o.equal (o.insert x (o.insert x s)) (o.insert x s) = true
  insert_comm (x y : α) (s : S) :
    o.equal (o.insert x (o.insert y s)) (o.insert y (o.insert x s)) = true
  contains_empty (x : α) : o.contains x o.empty = false
  contains_insert (x y : α) (s : S) :
    o.contains y (o.insert x s) = (decide (x = y) || o.contains y s)
  erase_empty (x : α) : o.equal (o.erase x o.empty) o.empty = true
  erase_insert (x y : α) (s : S) :
    o.equal (o.erase x (o.insert y s))
      (if x = y then o.erase x s else o.insert y (o.erase x s)) = true
  isEmpty_empty : o.isEmpty o.empty = true
  isEmpty_insert (x : α) (s : S) : o.isEmpty (o.insert x s) = false

/-- A concrete implementation must justify its equality test by membership. -/
structure SetModel (o : SetOps α S) (items : S → List α) : Prop where
  empty : items o.empty = []
  insert (x z : α) (s : S) : z ∈ items (o.insert x s) ↔ z = x ∨ z ∈ items s
  erase (x z : α) (s : S) : z ∈ items (o.erase x s) ↔ z ∈ items s ∧ z ≠ x
  contains (x : α) (s : S) : o.contains x s = true ↔ x ∈ items s
  isEmpty (s : S) : o.isEmpty s = true ↔ items s = []
  equal (s t : S) : o.equal s t = true ↔ ∀ z, z ∈ items s ↔ z ∈ items t

namespace SetModel

variable {o : SetOps α S} {items : S → List α}

theorem laws [DecidableEq α] (h : SetModel o items) : SetLaws o where
  insert_idem x s := by
    apply (h.equal _ _).mpr
    intro z
    simp only [h.insert, or_self_left]
  insert_comm x y s := by
    apply (h.equal _ _).mpr
    intro z
    simp only [h.insert]
    exact or_left_comm
  contains_empty x := by simp [Bool.eq_false_iff, h.contains, h.empty]
  contains_insert x y s := by
    apply Bool.eq_iff_iff.mpr
    simp only [h.contains, h.insert, Bool.or_eq_true, decide_eq_true_eq]
    exact or_congr eq_comm Iff.rfl
  erase_empty x := by
    apply (h.equal _ _).mpr
    simp [h.erase, h.empty]
  erase_insert x y s := by
    apply (h.equal _ _).mpr
    intro z
    by_cases hxy : x = y
    · subst y
      rw [if_pos rfl]
      simp only [h.erase, h.insert]
      exact ⟨fun ⟨a, b⟩ => ⟨a.resolve_left b, b⟩, fun ⟨a, b⟩ => ⟨.inr a, b⟩⟩
    · simp only [if_neg hxy, h.erase, h.insert]
      constructor
      · rintro ⟨a | a, b⟩
        · exact .inl a
        · exact .inr ⟨a, b⟩
      · rintro (rfl | ⟨a, b⟩)
        · exact ⟨.inl rfl, Ne.symm hxy⟩
        · exact ⟨.inr a, b⟩
  isEmpty_empty := (h.isEmpty _).mpr h.empty
  isEmpty_insert x s := by
    apply Bool.eq_false_iff.mpr
    intro e
    have hx := (h.insert x x s).mpr (.inl rfl)
    rw [(h.isEmpty _).mp e] at hx
    exact List.not_mem_nil hx

theorem mem_ofList (h : SetModel o items) (z : α) (xs : List α) :
    z ∈ items (o.ofList xs) ↔ z ∈ xs := by
  induction xs with
  | nil => simp [SetOps.ofList, h.empty]
  | cons x xs ih =>
    change z ∈ items (o.insert x (o.ofList xs)) ↔ z ∈ x :: xs
    rw [h.insert, ih, List.mem_cons]

/-- The concrete generator implements membership in the original input. -/
theorem contains_ofList (h : SetModel o items) (z : α) (xs : List α) :
    o.contains z (o.ofList xs) = true ↔ z ∈ xs :=
  (h.contains z _).trans (h.mem_ofList z xs)

end SetModel

def render [ToString α] (xs : List α) : String :=
  "{" ++ String.intercalate "," (xs.map toString) ++ "}"

section Unordered

variable [DecidableEq α]

def subset (xs ys : List α) : Bool := xs.all fun x => decide (x ∈ ys)

def sameMembers (xs ys : List α) : Bool := subset xs ys && subset ys xs

theorem subset_iff (xs ys : List α) :
    subset xs ys = true ↔ ∀ x, x ∈ xs → x ∈ ys := by
  simp only [subset, List.all_eq_true, decide_eq_true_eq]

theorem sameMembers_iff (xs ys : List α) :
    sameMembers xs ys = true ↔ ∀ x, x ∈ xs ↔ x ∈ ys := by
  rw [sameMembers, Bool.and_eq_true, subset_iff, subset_iff]
  exact ⟨fun ⟨a,b⟩ x => ⟨a x,b x⟩, fun h => ⟨fun x => (h x).mp, fun x => (h x).mpr⟩⟩

/-! ## 2.1. Unordered lists with duplicates -/

structure DuplicateSet (α : Type u) where
  items : List α

namespace DuplicateSet

def empty : DuplicateSet α := ⟨[]⟩
def insert (x : α) (s : DuplicateSet α) : DuplicateSet α := ⟨x :: s.items⟩
def erase (x : α) (s : DuplicateSet α) : DuplicateSet α :=
  ⟨s.items.filter fun y => decide (y ≠ x)⟩
def contains (x : α) (s : DuplicateSet α) : Bool := decide (x ∈ s.items)
def isEmpty (s : DuplicateSet α) : Bool := s.items.isEmpty

instance : BEq (DuplicateSet α) := ⟨fun s t => sameMembers s.items t.items⟩
instance [ToString α] : ToString (DuplicateSet α) := ⟨fun s => render s.items⟩

def ops : SetOps α (DuplicateSet α) := ⟨empty, insert, erase, contains, isEmpty, (· == ·)⟩

theorem model : SetModel (ops (α := α)) items where
  empty := rfl
  insert _ _ _ := List.mem_cons
  erase x z s := by simp only [ops, erase, List.mem_filter, decide_eq_true_eq]
  contains _ _ := decide_eq_true_iff
  isEmpty _ := List.isEmpty_iff
  equal _ _ := sameMembers_iff _ _

theorem laws : SetLaws (ops (α := α)) := model.laws

end DuplicateSet

/-! ## 2.2. Unordered lists without duplicates -/

structure DistinctSet (α : Type u) where
  items : List α
  nodup : items.Nodup

namespace DistinctSet

def empty : DistinctSet α := ⟨[], List.nodup_nil⟩
def insert (x : α) (s : DistinctSet α) : DistinctSet α :=
  if h : x ∈ s.items then s else ⟨x :: s.items, List.nodup_cons.mpr ⟨h, s.nodup⟩⟩
def erase (x : α) (s : DistinctSet α) : DistinctSet α :=
  ⟨s.items.filter fun y => decide (y ≠ x), List.Pairwise.filter _ s.nodup⟩
def contains (x : α) (s : DistinctSet α) : Bool := decide (x ∈ s.items)
def isEmpty (s : DistinctSet α) : Bool := s.items.isEmpty

instance : BEq (DistinctSet α) := ⟨fun s t => sameMembers s.items t.items⟩
instance [ToString α] : ToString (DistinctSet α) := ⟨fun s => render s.items⟩

def ops : SetOps α (DistinctSet α) := ⟨empty, insert, erase, contains, isEmpty, (· == ·)⟩

theorem model : SetModel (ops (α := α)) items where
  empty := rfl
  insert x z s := by
    change z ∈ (insert x s).items ↔ _
    unfold insert
    split
    · next hx => exact ⟨Or.inr, fun h => h.elim (fun e => e.symm ▸ hx) id⟩
    · exact List.mem_cons
  erase x z s := by simp only [ops, erase, List.mem_filter, decide_eq_true_eq]
  contains _ _ := decide_eq_true_iff
  isEmpty _ := List.isEmpty_iff
  equal _ _ := sameMembers_iff _ _

theorem laws : SetLaws (ops (α := α)) := model.laws

end DistinctSet

end Unordered

/-! ## 2.3. Strictly increasing lists -/

structure OrderedSet (α : Type u) [LT α] where
  items : List α
  sorted : items.Pairwise (· < ·)

namespace OrderedSet

variable [LT α]

def empty : OrderedSet α := ⟨[], .nil⟩
def isEmpty (s : OrderedSet α) : Bool := s.items.isEmpty

instance [ToString α] : ToString (OrderedSet α) := ⟨fun s => render s.items⟩
instance [DecidableEq α] : BEq (OrderedSet α) := ⟨fun s t => decide (s.items = t.items)⟩

/-- Because sorted lists are canonical, comparing their stored data is exact. -/
theorem equal_iff_eq [DecidableEq α] (s t : OrderedSet α) : (s == t) = true ↔ s = t := by
  change decide (s.items = t.items) = true ↔ _
  rw [decide_eq_true_eq]
  cases s
  cases t
  exact ⟨fun h => by cases h; rfl, fun h => congrArg items h⟩

section Order
variable [LE α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
variable {x y : α} {xs ys : List α}

theorem lt_ne (h : x < y) : x ≠ y :=
  fun e => (Std.lt_iff_le_and_not_ge.mp h).2 (e ▸ Std.le_refl y)

theorem nodup (s : OrderedSet α) : s.items.Nodup :=
  s.sorted.imp (fun h => lt_ne h)

theorem head_le (h : (x :: xs).Pairwise (· < ·)) (hy : y ∈ x :: xs) : x ≤ y := by
  rcases List.mem_cons.mp hy with rfl | hy
  · exact Std.le_refl _
  · exact Std.le_of_lt ((List.pairwise_cons.mp h).1 _ hy)

/-- Equality of strictly increasing lists is determined by their elements. -/
theorem canonical (hx : xs.Pairwise (· < ·)) (hy : ys.Pairwise (· < ·))
    (h : ∀ z, z ∈ xs ↔ z ∈ ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    exact (List.eq_nil_iff_forall_not_mem.mpr fun z hz => List.not_mem_nil ((h z).mpr hz)).symm
  | cons x xs ih =>
    cases ys with
    | nil => exact False.elim (List.not_mem_nil ((h x).mp (.head _)))
    | cons y ys =>
      have e : x = y := Std.le_antisymm (head_le hx ((h y).mpr (.head _)))
        (head_le hy ((h x).mp (.head _)))
      subst y
      obtain ⟨ax, bx⟩ := List.pairwise_cons.mp hx
      obtain ⟨ay, bys⟩ := List.pairwise_cons.mp hy
      apply congrArg (List.cons x)
      apply ih bx bys
      intro z
      constructor
      · intro hz
        exact (List.mem_cons.mp ((h z).mp (.tail _ hz))).resolve_left (lt_ne (ax _ hz)).symm
      · intro hz
        exact (List.mem_cons.mp ((h z).mpr (.tail _ hz))).resolve_left (lt_ne (ay _ hz)).symm

variable [DecidableLT α]

def add (x : α) : List α → List α
  | [] => [x]
  | y :: ys =>
    if y < x then y :: add x ys
    else if x < y then x :: y :: ys
    else y :: ys

def remove (x : α) : List α → List α
  | [] => []
  | y :: ys =>
    if y < x then y :: remove x ys
    else if x < y then y :: ys
    else ys

theorem mem_add (x z : α) (xs : List α) : z ∈ add x xs ↔ z = x ∨ z ∈ xs := by
  induction xs with
  | nil => exact List.mem_cons
  | cons y ys ih =>
    rw [add]
    split
    · simp only [List.mem_cons, ih]
      exact or_left_comm
    · next hy =>
      split
      · exact List.mem_cons
      · next hx =>
        have e := Std.le_antisymm (Std.not_lt.mp hy) (Std.not_lt.mp hx)
        subst y
        simp only [List.mem_cons, or_self_left]

theorem sorted_add (x : α) (h : xs.Pairwise (· < ·)) : (add x xs).Pairwise (· < ·) := by
  induction xs with
  | nil => simp [add]
  | cons y ys ih =>
    obtain ⟨a, b⟩ := List.pairwise_cons.mp h
    rw [add]
    split
    · next hlt =>
      apply List.pairwise_cons.mpr
      refine ⟨?_, ih b⟩
      intro z hz
      rcases (mem_add _ _ _).mp hz with rfl | hz
      · exact hlt
      · exact a z hz
    · split
      · next hlt =>
        exact List.pairwise_cons.mpr ⟨fun _ hz => Std.lt_of_lt_of_le hlt (head_le h hz), h⟩
      · exact h

variable [DecidableEq α]

/-- On a sorted list the early stopping deletion erases precisely the target. -/
theorem remove_eq_filter (x : α) (h : xs.Pairwise (· < ·)) :
    remove x xs = xs.filter (fun y => decide (y ≠ x)) := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    obtain ⟨a,b⟩ := List.pairwise_cons.mp h
    rw [remove]
    split
    · next hlt =>
      rw [List.filter_cons_of_pos (p := fun y => decide (y ≠ x)) (decide_eq_true (lt_ne hlt)), ih b]
    · next hy =>
      split
      · next hx =>
        symm
        exact List.filter_eq_self.mpr fun _ hz =>
          decide_eq_true (lt_ne (Std.lt_of_lt_of_le hx (head_le h hz))).symm
      · next hx =>
        have e := Std.le_antisymm (Std.not_lt.mp hy) (Std.not_lt.mp hx)
        subst y
        rw [List.filter_cons_of_neg (by simp)]
        exact (List.filter_eq_self.mpr fun _ hz => decide_eq_true (lt_ne (a _ hz)).symm).symm

def insert (x : α) (s : OrderedSet α) : OrderedSet α :=
  ⟨add x s.items, sorted_add x s.sorted⟩

def erase (x : α) (s : OrderedSet α) : OrderedSet α :=
  ⟨remove x s.items, by
    rw [remove_eq_filter x s.sorted]
    exact List.Pairwise.filter _ s.sorted⟩

variable [DecidableLE α]

def contains (x : α) (s : OrderedSet α) : Bool :=
  decide (x ∈ s.items.takeWhile fun y => decide (y ≤ x))

omit [DecidableLT α] [DecidableEq α] in
theorem mem_prefix (x : α) (h : xs.Pairwise (· < ·)) :
    x ∈ xs.takeWhile (fun y => decide (y ≤ x)) ↔ x ∈ xs := by
  induction xs with
  | nil => exact Iff.rfl
  | cons y ys ih =>
    simp only [List.takeWhile_cons, decide_eq_true_eq]
    split
    · rw [List.mem_cons, List.mem_cons, ih (List.pairwise_cons.mp h).2]
    · next hnot =>
      exact ⟨fun hx => False.elim (List.not_mem_nil hx), fun hx => False.elim (hnot (head_le h hx))⟩

def ops : SetOps α (OrderedSet α) := ⟨empty, insert, erase, contains, isEmpty, (· == ·)⟩

theorem model : SetModel (ops (α := α)) items where
  empty := rfl
  insert _ _ _ := mem_add _ _ _
  erase x z s := by
    simp only [ops, erase, remove_eq_filter x s.sorted, List.mem_filter, decide_eq_true_eq]
  contains x s := by
    simp only [ops, contains, decide_eq_true_eq, mem_prefix x s.sorted]
  isEmpty _ := List.isEmpty_iff
  equal s t := by
    change decide (s.items = t.items) = true ↔ _
    rw [decide_eq_true_eq]
    exact ⟨fun h z => h ▸ Iff.rfl, canonical s.sorted t.sorted⟩

theorem laws : SetLaws (ops (α := α)) := model.laws

end Order
end OrderedSet
end Topic17

/-! ## 4. Element comparisons in the two equality algorithms

Count one comparison per inspected pair of elements. The following
instrumented scans ignore allocation, pointer checks and proof terms.
-/
namespace Topic17.Cost
universe u

variable {α : Type u} [DecidableEq α]

def search (x : α) : List α → Nat
  | [] => 0
  | y :: ys => if x = y then 1 else search x ys + 1

theorem search_bound (x : α) (ys : List α) : search x ys ≤ ys.length := by
  induction ys with
  | nil => exact Nat.le_refl 0
  | cons y ys ih =>
    rw [search, List.length_cons]
    split
    · exact Nat.succ_le_succ (Nat.zero_le _)
    · exact Nat.succ_le_succ ih

/-- Stop an inclusion test at its first missing member. -/
def inclusion : List α → List α → Nat
  | [], _ => 0
  | x :: xs, ys => search x ys + if x ∈ ys then inclusion xs ys else 0

theorem inclusion_bound (xs ys : List α) : inclusion xs ys ≤ xs.length * ys.length := by
  induction xs with
  | nil => simp [inclusion]
  | cons x xs ih =>
    rw [inclusion, List.length_cons, Nat.succ_mul, Nat.add_comm]
    apply Nat.add_le_add _ (search_bound x ys)
    split
    · exact ih
    · exact Nat.zero_le _

def unorderedEq (xs ys : List α) : Nat :=
  inclusion xs ys + if subset xs ys then inclusion ys xs else 0

theorem unorderedEq_bound (xs ys : List α) :
    unorderedEq xs ys ≤ 2 * (xs.length * ys.length) := by
  rw [unorderedEq, Nat.two_mul]
  apply Nat.add_le_add (inclusion_bound xs ys)
  split
  · rw [Nat.mul_comm]
    exact inclusion_bound ys xs
  · exact Nat.zero_le _

/-- Structural comparison of two canonical lists, stopping at a mismatch. -/
def orderedEq : List α → List α → Nat
  | x :: xs, y :: ys => if x = y then orderedEq xs ys + 1 else 1
  | _, _ => 0

theorem orderedEq_bound (xs ys : List α) :
    orderedEq xs ys ≤ min xs.length ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    cases ys with
    | nil => exact Nat.zero_le _
    | cons y ys =>
      rw [orderedEq, List.length_cons, List.length_cons, Nat.succ_min_succ]
      split
      · exact Nat.succ_le_succ (ih ys)
      · exact Nat.succ_le_succ (Nat.zero_le _)

end Topic17.Cost
