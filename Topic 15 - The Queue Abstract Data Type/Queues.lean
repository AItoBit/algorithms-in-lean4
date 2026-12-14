import Init

/-!
# Topic 15 · The queue abstract data type

Based on José A. Alonso Jiménez's lecture notes (12 July 2025).
https://jaalonso.github.io/materias/PFconHaskell/temas/tema-15.html

Insertion takes place at the back. The two operations at the front
return none when there is no element to observe or remove.
-/

set_option autoImplicit false

namespace Topic15

universe u v
variable {α : Type u} {Q : Type v}

/-! ## 1. Interface, FIFO laws and validity -/

structure QueueOps (α : Type u) (Q : Type v) where
  empty : Q
  enqueue : α → Q → Q
  front? : Q → Option α
  dequeue? : Q → Option Q
  isEmpty : Q → Bool
  valid : Q → Bool

/-- As in the original generator, enqueue the rightmost input first. -/
def QueueOps.ofList (ops : QueueOps α Q) (xs : List α) : Q :=
  xs.foldr ops.enqueue ops.empty

/-- A nonempty queue must actually yield a value and a remainder.
The remainder comparison uses the equality appropriate to each representation. -/
structure QueueLaws (ops : QueueOps α Q) (same : Q → Q → Prop) : Prop where
  front_singleton (x : α) : ops.front? (ops.enqueue x ops.empty) = some x
  front_enqueue (x : α) (q : Q) : ops.isEmpty q = false →
    ops.front? (ops.enqueue x q) = ops.front? q
  dequeue_singleton (x : α) : ops.dequeue? (ops.enqueue x ops.empty) = some ops.empty
  dequeue_enqueue (x : α) (q : Q) : ops.isEmpty q = false →
    ∃ r t, ops.dequeue? q = some r ∧ ops.dequeue? (ops.enqueue x q) = some t ∧
      same t (ops.enqueue x r)
  isEmpty_empty : ops.isEmpty ops.empty = true
  isEmpty_enqueue (x : α) (q : Q) : ops.isEmpty (ops.enqueue x q) = false
  valid_empty : ops.valid ops.empty = true
  valid_enqueue (x : α) (q : Q) : ops.valid q = true → ops.valid (ops.enqueue x q) = true
  valid_dequeue (q : Q) : ops.valid q = true → ops.isEmpty q = false →
    ∃ r, ops.dequeue? q = some r ∧ ops.valid r = true
  front_exists (q : Q) : ops.isEmpty q = false → ∃ x, ops.front? q = some x

theorem QueueLaws.valid_ofList {ops : QueueOps α Q} {same : Q → Q → Prop}
    (laws : QueueLaws ops same) (xs : List α) : ops.valid (ops.ofList xs) = true := by
  induction xs with
  | nil => exact laws.valid_empty
  | cons x xs ih => exact laws.valid_enqueue x (ops.ofList xs) ih

def render [ToString α] (xs : List α) : String :=
  "C [" ++ String.intercalate "," (xs.map toString) ++ "]"

/-! ## 2.1. A single list in FIFO order -/

structure ListQueue (α : Type u) where
  items : List α
  deriving DecidableEq

namespace ListQueue

def empty : ListQueue α := ⟨[]⟩
def enqueue (x : α) (q : ListQueue α) : ListQueue α := ⟨q.items ++ [x]⟩
def front? (q : ListQueue α) : Option α := q.items.head?
def dequeue? (q : ListQueue α) : Option (ListQueue α) := q.items.tail?.map mk
def isEmpty (q : ListQueue α) : Bool := q.items.isEmpty
def valid (_ : ListQueue α) : Bool := true
instance [ToString α] : ToString (ListQueue α) := ⟨fun q => render q.items⟩

def ops : QueueOps α (ListQueue α) := ⟨empty, enqueue, front?, dequeue?, isEmpty, valid⟩

theorem laws : QueueLaws (ops (α := α)) Eq where
  front_singleton _ := rfl
  front_enqueue x
    | ⟨[]⟩, h => by contradiction
    | ⟨_ :: _⟩, _ => rfl
  dequeue_singleton _ := rfl
  dequeue_enqueue x
    | ⟨[]⟩, h => by contradiction
    | ⟨_ :: xs⟩, _ => ⟨⟨xs⟩, ⟨xs ++ [x]⟩, rfl, rfl, rfl⟩
  isEmpty_empty := rfl
  isEmpty_enqueue x q := by rcases q with ⟨_ | _⟩ <;> rfl
  valid_empty := rfl
  valid_enqueue _ _ _ := rfl
  valid_dequeue
    | ⟨[]⟩, _, h => by contradiction
    | ⟨_ :: xs⟩, _, _ => ⟨⟨xs⟩, rfl, rfl⟩
  front_exists
    | ⟨[]⟩, h => by contradiction
    | ⟨x :: _⟩, _ => ⟨x, rfl⟩

end ListQueue

/-! ## 2.2. A front list and a reversed rear list -/

structure TwoListQueue (α : Type u) where
  front : List α
  rear : List α
  deriving DecidableEq

namespace TwoListQueue

def contents (q : TwoListQueue α) : List α := q.front ++ q.rear.reverse
def valid (q : TwoListQueue α) : Bool := !q.front.isEmpty || q.rear.isEmpty
def isEmpty (q : TwoListQueue α) : Bool := q.front.isEmpty
def empty : TwoListQueue α := ⟨[], []⟩

/-- Rotate the rear only when the front has run out. -/
def normalize : TwoListQueue α → TwoListQueue α
  | ⟨[], ys⟩ => ⟨ys.reverse, []⟩
  | q => q

def enqueue (x : α) (q : TwoListQueue α) : TwoListQueue α :=
  normalize ⟨q.front, x :: q.rear⟩

def front? (q : TwoListQueue α) : Option α := q.front.head?

def dequeue? : TwoListQueue α → Option (TwoListQueue α)
  | ⟨[], _⟩ => none
  | ⟨_ :: xs, ys⟩ => some (normalize ⟨xs, ys⟩)

instance [ToString α] : ToString (TwoListQueue α) := ⟨fun q => render q.contents⟩

/-- The lecture's equality rejects invalid encodings, even against themselves. -/
def Same (p q : TwoListQueue α) : Prop :=
  p.valid = true ∧ q.valid = true ∧ p.contents = q.contents

def equal [DecidableEq α] (p q : TwoListQueue α) : Bool :=
  p.valid && q.valid && decide (p.contents = q.contents)

theorem equal_iff [DecidableEq α] (p q : TwoListQueue α) :
    equal p q = true ↔ Same p q := by
  simp only [equal, Same, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

theorem valid_iff (q : TwoListQueue α) :
    q.valid = true ↔ (q.front = [] → q.rear = []) := by
  rcases q with ⟨_ | _, _ | _⟩ <;> simp [valid]

theorem valid_normalize (q : TwoListQueue α) : q.normalize.valid = true := by
  rcases q with ⟨_ | _, ys⟩
  · exact (valid_iff _).mpr (fun _ => rfl)
  · rfl

theorem contents_normalize (q : TwoListQueue α) : q.normalize.contents = q.contents := by
  rcases q with ⟨_ | _, ys⟩
  · exact List.append_nil ys.reverse
  · rfl

theorem valid_enqueue (x : α) (q : TwoListQueue α) : (enqueue x q).valid = true :=
  valid_normalize _

theorem contents_enqueue (x : α) (q : TwoListQueue α) :
    (enqueue x q).contents = q.contents ++ [x] := by
  unfold enqueue
  rw [contents_normalize]
  simp only [contents, List.reverse_cons, List.append_assoc]

theorem contents_front (q : TwoListQueue α) (h : q.valid = true) :
    q.front? = q.contents.head? := by
  rcases q with ⟨_ | _, _ | _⟩ <;> first | rfl | contradiction

theorem contents_dequeue (q : TwoListQueue α) (h : q.valid = true) :
    q.dequeue?.map contents = q.contents.tail? := by
  rcases q with ⟨_ | ⟨x, xs⟩, ys⟩
  · have hy : ys = [] := (valid_iff _).mp h rfl
    subst ys
    rfl
  · exact congrArg some (contents_normalize ⟨xs, ys⟩)

theorem contents_isEmpty (q : TwoListQueue α) (h : q.valid = true) :
    q.isEmpty = q.contents.isEmpty := by
  rcases q with ⟨_ | _, _ | _⟩ <;> first | rfl | contradiction

theorem nonempty_enqueue (x : α) (q : TwoListQueue α) :
    (enqueue x q).isEmpty = false := by
  rw [contents_isEmpty _ (valid_enqueue x q), contents_enqueue]
  cases q.contents <;> rfl

theorem rotate_enqueue (x : α) (xs ys : List α) :
    Same (normalize ⟨xs, x :: ys⟩) (enqueue x (normalize ⟨xs, ys⟩)) := by
  refine ⟨valid_normalize _, valid_enqueue _ _, ?_⟩
  rw [contents_normalize, contents_enqueue, contents_normalize]
  simp only [contents, List.reverse_cons, List.append_assoc]

def ops : QueueOps α (TwoListQueue α) := ⟨empty, enqueue, front?, dequeue?, isEmpty, valid⟩

theorem laws : QueueLaws (ops (α := α)) Same where
  front_singleton _ := rfl
  front_enqueue x
    | ⟨[], _⟩, h => by contradiction
    | ⟨_ :: _, _⟩, _ => rfl
  dequeue_singleton _ := rfl
  dequeue_enqueue x
    | ⟨[], _⟩, h => by contradiction
    | ⟨_ :: xs, ys⟩, _ =>
      ⟨normalize ⟨xs, ys⟩, normalize ⟨xs, x :: ys⟩, rfl, rfl, rotate_enqueue x xs ys⟩
  isEmpty_empty := rfl
  isEmpty_enqueue := nonempty_enqueue
  valid_empty := rfl
  valid_enqueue x q _ := valid_enqueue x q
  valid_dequeue
    | ⟨[], _⟩, _, h => by contradiction
    | ⟨_ :: xs, ys⟩, _, _ => ⟨normalize ⟨xs, ys⟩, rfl, valid_normalize _⟩
  front_exists
    | ⟨[], _⟩, h => by contradiction
    | ⟨x :: _, _⟩, _ => ⟨x, rfl⟩

end TwoListQueue

/-! ## 3. Generator semantics -/

theorem generated_contents (xs : List α) :
    (TwoListQueue.ops.ofList xs).contents = (ListQueue.ops.ofList xs).items := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    exact (TwoListQueue.contents_enqueue x (TwoListQueue.ops.ofList xs)).trans
      (congrArg (fun ys => ys ++ [x]) ih)

theorem generated_order (xs : List α) :
    (ListQueue.ops.ofList xs).items = xs.reverse := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    exact (congrArg (fun ys => ys ++ [x]) ih).trans List.reverse_cons.symm

end Topic15
