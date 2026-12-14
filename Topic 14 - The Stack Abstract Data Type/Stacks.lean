import Init

/-!
# Topic 14 · The stack abstract data type

Based on José A. Alonso Jiménez's lecture notes (12 July 2025).
https://jaalonso.github.io/materias/PFconHaskell/temas/tema-14.html

The front of the list is the top of the stack. Both partial operations in
the Haskell interface return an Option here, so empty inputs are explicit.
-/

set_option autoImplicit false

namespace Topic14

universe u v
variable {α : Type u} {S : Type v}

/-! ## 1–2. Interface and four representation-independent laws -/

structure StackOps (α : Type u) (S : Type v) where
  empty : S
  push : α → S → S
  top? : S → Option α
  pop? : S → Option S
  isEmpty : S → Bool

structure StackLaws (ops : StackOps α S) : Prop where
  top_push (x : α) (s : S) : ops.top? (ops.push x s) = some x
  pop_push (x : α) (s : S) : ops.pop? (ops.push x s) = some s
  isEmpty_empty : ops.isEmpty ops.empty = true
  isEmpty_push (x : α) (s : S) : ops.isEmpty (ops.push x s) = false

/-- The list generator in §4.2 puts the first element on top. -/
def StackOps.ofList (ops : StackOps α S) (xs : List α) : S :=
  xs.foldr ops.push ops.empty

/-! ## 3.1. Algebraic stacks -/

inductive Stack (α : Type u) where
  | empty
  | push (x : α) (rest : Stack α)
  deriving DecidableEq

namespace Stack

def top? : Stack α → Option α
  | .empty => none
  | .push x _ => some x

def pop? : Stack α → Option (Stack α)
  | .empty => none
  | .push _ s => some s

def isEmpty : Stack α → Bool
  | .empty => true
  | .push .. => false

def render [ToString α] : Stack α → String
  | .empty => "-"
  | .push x s => toString x ++ "|" ++ render s

instance [ToString α] : ToString (Stack α) := ⟨render⟩

def ops : StackOps α (Stack α) := ⟨empty, push, top?, pop?, isEmpty⟩

theorem laws : StackLaws (ops (α := α)) where
  top_push _ _ := rfl
  pop_push _ _ := rfl
  isEmpty_empty := rfl
  isEmpty_push _ _ := rfl

@[simp] theorem top_empty : top? (empty : Stack α) = none := rfl
@[simp] theorem pop_empty : pop? (empty : Stack α) = none := rfl

end Stack

/-! ## 3.2. List-backed stacks -/

structure ListStack (α : Type u) where
  items : List α
  deriving DecidableEq

namespace ListStack

def empty : ListStack α := ⟨[]⟩
def push (x : α) (s : ListStack α) : ListStack α := ⟨x :: s.items⟩
def top? (s : ListStack α) : Option α := s.items.head?
def pop? (s : ListStack α) : Option (ListStack α) := s.items.tail?.map mk
def isEmpty (s : ListStack α) : Bool := s.items.isEmpty

def render [ToString α] (s : ListStack α) : String :=
  s.items.foldr (fun x out => toString x ++ "|" ++ out) "-"

instance [ToString α] : ToString (ListStack α) := ⟨render⟩

def ops : StackOps α (ListStack α) := ⟨empty, push, top?, pop?, isEmpty⟩

theorem laws : StackLaws (ops (α := α)) where
  top_push _ _ := rfl
  pop_push _ _ := rfl
  isEmpty_empty := rfl
  isEmpty_push _ _ := rfl

@[simp] theorem top_empty : top? (empty : ListStack α) = none := rfl
@[simp] theorem pop_empty : pop? (empty : ListStack α) = none := rfl

end ListStack

/-! ## 4. Representation independence and the generator -/

def Stack.toListStack : Stack α → ListStack α
  | .empty => .empty
  | .push x s => .push x (toListStack s)

def ListStack.toStack (s : ListStack α) : Stack α := Stack.ops.ofList s.items

@[simp] theorem toStack_toListStack (s : Stack α) : s.toListStack.toStack = s := by
  induction s with
  | empty => rfl
  | push x _ ih => exact congrArg (Stack.push x) ih

@[simp] theorem toListStack_toStack (s : ListStack α) : s.toStack.toListStack = s := by
  rcases s with ⟨xs⟩
  induction xs with
  | nil => rfl
  | cons x _ ih => exact congrArg (ListStack.push x) ih

theorem convert_empty :
    (Stack.empty : Stack α).toListStack = ListStack.empty := rfl

theorem convert_push (x : α) (s : Stack α) :
    (Stack.push x s).toListStack = ListStack.push x s.toListStack := rfl

theorem convert_top (s : Stack α) : s.toListStack.top? = s.top? := by
  cases s <;> rfl

theorem convert_pop (s : Stack α) :
    s.toListStack.pop? = s.pop?.map Stack.toListStack := by
  cases s <;> rfl

theorem convert_isEmpty (s : Stack α) : s.toListStack.isEmpty = s.isEmpty := by
  cases s <;> rfl

theorem convert_render [ToString α] (s : Stack α) :
    s.toListStack.render = s.render := by
  induction s with
  | empty => rfl
  | push x _ ih => exact congrArg (fun out => toString x ++ "|" ++ out) ih

/-- Generating the same input in either representation gives the same stack. -/
theorem convert_ofList (xs : List α) :
    (Stack.ops.ofList xs).toListStack = ListStack.ops.ofList xs := by
  induction xs with
  | nil => rfl
  | cons x _ ih => exact congrArg (ListStack.push x) ih

end Topic14
