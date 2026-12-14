import Init

/-!
# Topic 16 · The priority queue abstract data type

Based on José A. Alonso Jiménez's lecture notes, §§1–3.
https://jaalonso.github.io/materias/PFconHaskell/temas/tema-16.html

The smallest element comes first. The list is exposed so that the validity
test can also be run on malformed inputs. The heap variant belongs to Topic 20.
-/

set_option autoImplicit false

namespace Topic16

universe u

structure PriorityQueue (α : Type u) where
  items : List α
  deriving DecidableEq

namespace PriorityQueue

variable {α : Type u}

def empty : PriorityQueue α := ⟨[]⟩
def first? (q : PriorityQueue α) : Option α := q.items.head?
def rest? (q : PriorityQueue α) : Option (PriorityQueue α) := q.items.tail?.map mk
def isEmpty (q : PriorityQueue α) : Bool := q.items.isEmpty

instance [ToString α] : ToString (PriorityQueue α) where
  toString q := "CP [" ++ String.intercalate "," (q.items.map toString) ++ "]"

@[simp] theorem first_empty : first? (empty : PriorityQueue α) = none := rfl
@[simp] theorem rest_empty : rest? (empty : PriorityQueue α) = none := rfl
@[simp] theorem isEmpty_empty : isEmpty (empty : PriorityQueue α) = true := rfl

variable [LE α] [DecidableLE α]

/-- Scan adjacent pairs, accepting equal priorities. -/
def ordered : List α → Bool
  | [] => true
  | [_] => true
  | a :: b :: xs => if a ≤ b then ordered (b :: xs) else false

def valid (q : PriorityQueue α) : Bool := ordered q.items

/-- On a linear order, passing every element ≤ x inserts before the
first element strictly greater than x. All duplicates are retained. -/
def ins (x : α) : List α → List α
  | [] => [x]
  | a :: xs => if a ≤ x then a :: ins x xs else x :: a :: xs

def insert (x : α) (q : PriorityQueue α) : PriorityQueue α := ⟨ins x q.items⟩

/-- The right fold used by the generator in §3.2. -/
def ofList (xs : List α) : PriorityQueue α := xs.foldr insert empty

/-! ## Laws for insertion, observation and removal -/

theorem ins_after {a x : α} (h : a ≤ x) (xs : List α) :
    ins x (a :: xs) = a :: ins x xs := if_pos h

theorem ins_before {a x : α} (h : ¬ a ≤ x) (xs : List α) :
    ins x (a :: xs) = x :: a :: xs := if_neg h

@[simp] theorem first_insert_empty (x : α) : first? (insert x empty) = some x := rfl
@[simp] theorem rest_insert_empty (x : α) : rest? (insert x empty) = some empty := rfl

@[simp] theorem isEmpty_insert (x : α) (q : PriorityQueue α) :
    isEmpty (insert x q) = false := by
  change (ins x q.items).isEmpty = false
  cases q.items with
  | nil => rfl
  | cons a xs =>
    by_cases h : a ≤ x
    · rw [ins_after h]; rfl
    · rw [ins_before h]; rfl

/-- Insertion adds exactly one occurrence of x and preserves every old one. -/
theorem ins_perm (x : α) (xs : List α) : (ins x xs).Perm (x :: xs) := by
  induction xs with
  | nil => exact .refl _
  | cons a xs ih =>
    by_cases h : a ≤ x
    · rw [ins_after h]
      exact (ih.cons a).trans (.swap x a xs)
    · rw [ins_before h]

theorem ofList_perm (xs : List α) : (ofList xs).items.Perm xs := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact (ins_perm x (ofList xs).items).trans (ih.cons x)

variable [Std.IsLinearOrder α]

/-- Once x has been inserted the front is at most x, even on a raw list. -/
theorem ins_front (x : α) (xs : List α) :
    ∃ a ys, ins x xs = a :: ys ∧ a ≤ x := by
  cases xs with
  | nil => exact ⟨x, [], rfl, Std.IsPreorder.le_refl x⟩
  | cons a xs =>
    by_cases h : a ≤ x
    · exact ⟨a, ins x xs, ins_after h xs, h⟩
    · exact ⟨x, a :: xs, ins_before h xs, Std.IsPreorder.le_refl x⟩

theorem first_insert {x y : α} (h : x ≤ y) (q : PriorityQueue α) :
    first? (insert y (insert x q)) = first? (insert x q) := by
  obtain ⟨a, xs, ha, hax⟩ := ins_front x q.items
  change (ins y (ins x q.items)).head? = (ins x q.items).head?
  rw [ha, ins_after (Std.le_trans hax h)]
  rfl

theorem rest_insert {x y : α} (h : x ≤ y) (q : PriorityQueue α) :
    rest? (insert y (insert x q)) = (rest? (insert x q)).map (insert y) := by
  obtain ⟨a, xs, ha, hax⟩ := ins_front x q.items
  unfold insert
  change rest? ⟨ins y (ins x q.items)⟩ = (rest? ⟨ins x q.items⟩).map _
  rw [ha, ins_after (Std.le_trans hax h)]
  rfl

theorem ins_comm_of_not_le {x y : α} (h : ¬ y ≤ x) (xs : List α) :
    ins x (ins y xs) = ins y (ins x xs) := by
  have hxy : x ≤ y := Std.le_total.resolve_right h
  induction xs with
  | nil =>
    change ins x [y] = ins y [x]
    rw [ins_before h, ins_after hxy]
    rfl
  | cons a xs ih =>
    by_cases hax : a ≤ x
    · have hay := Std.le_trans hax hxy
      rw [ins_after hay, ins_after hax, ins_after hax, ins_after hay, ih]
    · rw [ins_before hax, ins_after hxy]
      by_cases hay : a ≤ y
      · rw [ins_after hay, ins_before hax]
      · rw [ins_before hay, ins_before h]

/-- No validity hypothesis is needed. The equal-priority case is reflexive. -/
theorem insert_comm (x y : α) (q : PriorityQueue α) :
    insert x (insert y q) = insert y (insert x q) := by
  apply congrArg (mk (α := α))
  by_cases hyx : y ≤ x
  · by_cases hxy : x ≤ y
    · rw [Std.le_antisymm hxy hyx]
    · exact (ins_comm_of_not_le hxy q.items).symm
  · exact ins_comm_of_not_le hyx q.items

/-! ## The invariant and the minimum specification -/

/-- The adjacent-pair scan guarantees a bound on the entire tail. -/
theorem ordered_cons (a : α) (xs : List α) :
    ordered (a :: xs) = true ↔ (∀ b ∈ xs, a ≤ b) ∧ ordered xs = true := by
  induction xs generalizing a with
  | nil => exact ⟨fun _ => ⟨fun b hb => (nomatch hb), rfl⟩, fun _ => rfl⟩
  | cons b xs ih =>
    change (if a ≤ b then ordered (b :: xs) else false) = true ↔ _
    constructor
    · intro ok
      by_cases h : a ≤ b
      · rw [if_pos h] at ok
        refine ⟨?_, ok⟩
        intro c hc
        cases hc with
        | head => exact h
        | tail _ hc => exact Std.le_trans h (((ih b).mp ok).1 c hc)
      · rw [if_neg h] at ok
        contradiction
    · intro ok
      rw [if_pos (ok.1 b (.head xs))]
      exact ok.2

theorem valid_iff (q : PriorityQueue α) :
    q.valid = true ↔ q.items.Pairwise (· ≤ ·) := by
  change ordered q.items = true ↔ _
  induction q.items with
  | nil => exact ⟨fun _ => .nil, fun _ => rfl⟩
  | cons a xs ih =>
    exact (ordered_cons a xs).trans
      ((and_congr_right (fun _ => ih)).trans List.pairwise_cons.symm)

theorem first_is_minimum (q : PriorityQueue α) (ok : q.valid = true)
    {a : α} (ha : q.first? = some a) : a ∈ q.items ∧ ∀ b ∈ q.items, a ≤ b := by
  rcases q with ⟨_ | ⟨x, xs⟩⟩
  · contradiction
  · change some x = some a at ha
    cases ha
    refine ⟨.head xs, ?_⟩
    intro b hb
    cases hb with
    | head => exact Std.IsPreorder.le_refl a
    | tail _ hb => exact ((ordered_cons a xs).mp ok).1 b hb

omit [Std.IsLinearOrder α] in
theorem ins_lower_bound {a x : α} (hax : a ≤ x) (xs : List α)
    (bound : ∀ b ∈ xs, a ≤ b) : ∀ b ∈ ins x xs, a ≤ b := by
  induction xs with
  | nil =>
    intro b hb
    change b ∈ [x] at hb
    cases hb with
    | head => exact hax
    | tail _ hb => nomatch hb
  | cons c xs ih =>
    by_cases hcx : c ≤ x
    · rw [ins_after hcx]
      intro b hb
      cases hb with
      | head => exact bound c (.head xs)
      | tail _ hb => exact ih (fun y hy => bound y (.tail c hy)) b hb
    · rw [ins_before hcx]
      intro b hb
      cases hb with
      | head => exact hax
      | tail _ hb => exact bound b hb

theorem valid_insert (x : α) (q : PriorityQueue α) (ok : q.valid = true) :
    (insert x q).valid = true := by
  change ordered q.items = true at ok
  change ordered (ins x q.items) = true
  revert ok
  induction q.items with
  | nil => intro _; rfl
  | cons a xs ih =>
    intro ok
    obtain ⟨bound, tailOk⟩ := (ordered_cons a xs).mp ok
    by_cases h : a ≤ x
    · rw [ins_after h]
      exact (ordered_cons a _).mpr ⟨ins_lower_bound h xs bound, ih tailOk⟩
    · rw [ins_before h]
      have hxa : x ≤ a := Std.le_total.resolve_right h
      refine (ordered_cons x _).mpr ⟨?_, ok⟩
      intro b hb
      cases hb with
      | head => exact hxa
      | tail _ hb => exact Std.le_trans hxa (bound b hb)

theorem valid_rest {q r : PriorityQueue α} (ok : q.valid = true)
    (h : q.rest? = some r) : r.valid = true := by
  rcases q with ⟨_ | ⟨x, xs⟩⟩
  · contradiction
  · change some (mk xs) = some r at h
    cases h
    exact ((ordered_cons x xs).mp ok).2

omit [Std.IsLinearOrder α] in
@[simp] theorem valid_empty : valid (empty : PriorityQueue α) = true := rfl

theorem valid_ofList (xs : List α) : (ofList xs).valid = true := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact valid_insert x (ofList xs) ih

end PriorityQueue
end Topic16
