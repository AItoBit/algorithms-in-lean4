import Std

/-!
# Topic 19 · Binary search trees

Based on José A. Alonso Jiménez's lecture notes and examples.
https://jaalonso.github.io/materias/PFconHaskell/temas/tema-19.html

Raw trees can be inspected, including malformed ones. The theorems below
make the invariant explicit wherever the algorithm relies on it.
-/

set_option autoImplicit false

namespace Topic19

universe u

inductive Tree (α : Type u) where
  | empty
  | node (key : α) (left right : Tree α)
  deriving DecidableEq, Repr

namespace Tree

variable {α : Type u}

/-! ## 1–2. Representation, traversals and operations -/

def render [ToString α] : Tree α → String
  | .empty => " -"
  | .node x l r => " (" ++ toString x ++ l.render ++ r.render ++ ")"

instance [ToString α] : ToString (Tree α) := ⟨render⟩

def elements : Tree α → List α
  | .empty => []
  | .node x l r => l.elements ++ x :: r.elements

def height : Tree α → Nat
  | .empty => 0
  | .node _ l r => 1 + max l.height r.height

def minimum? : Tree α → Option α
  | .empty => none
  | .node x .empty _ => some x
  | .node _ (.node y l r) _ => minimum? (.node y l r)

/-- Return the leftmost key and remove exactly that node in one descent. -/
def extractMin? : Tree α → Option (α × Tree α)
  | .empty => none
  | .node x l r =>
    match extractMin? l with
    | none => some (x, r)
    | some (m, t) => some (m, .node x t r)

/-- Remove the root. When both children exist, use the inorder successor. -/
def join : Tree α → Tree α → Tree α
  | .empty, r => r
  | .node y a b, r =>
    match extractMin? r with
    | none => .node y a b
    | some (m, t) => .node m (.node y a b) t

/-- Split at the upper median. Strictly increasing input gives a valid BST. -/
def fromSorted (xs : List α) : Tree α :=
  if _h : xs.length = 0 then .empty else
    let n := xs.length / 2
    match _hdrop : xs.drop n with
    | [] => .empty
    | x :: ys => .node x (fromSorted (xs.take n)) (fromSorted ys)
termination_by xs.length
decreasing_by
  · rw [List.length_take]
    omega
  · have := congrArg List.length _hdrop
    rw [List.length_drop, List.length_cons] at this
    omega

section Algorithms

variable [LT α] [DecidableLT α] [DecidableEq α]

def contains (x : α) : Tree α → Bool
  | .empty => false
  | .node y l r =>
    if x = y then true else if x < y then contains x l else contains x r

def insert (x : α) : Tree α → Tree α
  | .empty => .node x .empty .empty
  | .node y l r =>
    if x = y then .node y l r
    else if x < y then .node y (insert x l) r else .node y l (insert x r)

def erase (x : α) : Tree α → Tree α
  | .empty => .empty
  | .node y l r =>
    if x = y then join l r
    else if x < y then .node y (erase x l) r else .node y l (erase x r)

def ofList (xs : List α) : Tree α := xs.foldr insert .empty

def lessThanAll (x : α) (t : Tree α) : Bool := t.elements.all (fun y => decide (x < y))
def greaterThanAll (x : α) (t : Tree α) : Bool := t.elements.all (fun y => decide (y < x))

def valid : Tree α → Bool
  | .empty => true
  | .node x l r => l.valid && r.valid && l.greaterThanAll x && r.lessThanAll x

def Valid (t : Tree α) : Prop := t.valid = true

omit [DecidableEq α] in
theorem valid_empty : (empty : Tree α).Valid := rfl

omit [DecidableEq α] in
theorem valid_node {x : α} {l r : Tree α} :
    (node x l r).Valid ↔ l.Valid ∧ r.Valid ∧
      (∀ a ∈ l.elements, a < x) ∧ (∀ b ∈ r.elements, x < b) := by
  simp only [Valid, valid, greaterThanAll, lessThanAll, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq, and_assoc]

@[simp] theorem contains_empty (x : α) : contains x empty = false := rfl

theorem insert_ne_empty (x : α) (t : Tree α) : insert x t ≠ empty := by
  cases t <;> simp only [insert] <;> grind

theorem erase_insert (x : α) (t : Tree α) : erase x (insert x t) = erase x t := by
  induction t with
  | empty => simp [insert, erase, join]
  | node y l r il ir =>
    by_cases h : x = y
    · simp [insert, h]
    · by_cases k : x < y <;> simp [insert, erase, h, k, il, ir]

/-- The two searches follow the same branch until their paths diverge. -/
theorem contains_insert (x y : α) (t : Tree α) :
    contains y (insert x t) = (decide (x = y) || contains y t) := by
  induction t with
  | empty => simp [insert, contains, eq_comm]
  | node z l r il ir =>
    by_cases h : x = y
    · subst y
      by_cases hx : x = z
      · simp [insert, contains, hx]
      · by_cases b : x < z <;> simp [insert, contains, hx, b, il, ir]
    · by_cases hx : x = z
      · subst z
        simp [insert, h]
      · by_cases a : x < z <;> by_cases b : y < z <;>
          simp [insert, contains, h, hx, a, b, il, ir]

theorem contains_insert_self (x : α) (t : Tree α) : contains x (insert x t) = true := by
  simp [contains_insert]

theorem mem_elements_insert (x y : α) (t : Tree α) :
    y ∈ (insert x t).elements ↔ y = x ∨ y ∈ t.elements := by
  induction t with
  | empty => simp [insert, elements]
  | node z l r il ir =>
    by_cases h : x = z
    · subst z
      simp only [insert, if_true, elements, List.mem_append, List.mem_cons]
      grind
    · by_cases b : x < z <;>
        simp only [insert, h, b, if_true, if_false, elements, List.mem_append,
          List.mem_cons, il, ir] <;> grind

end Algorithms

/-! ## 3. Traversal facts that hold even for unvalidated trees -/

theorem elements_extractMin (t : Tree α) :
    match t.extractMin? with
    | none => t.elements = []
    | some (m, r) => t.elements = m :: r.elements := by
  induction t with
  | empty => rfl
  | node x l r il _ =>
    rw [extractMin?]
    cases h : l.extractMin? with
    | none => rw [h] at il; simp [elements, show l.elements = [] from il]
    | some p =>
      rcases p with ⟨m, t⟩
      rw [h] at il
      simp [elements, show l.elements = m :: t.elements from il]

theorem elements_join (l r : Tree α) : (join l r).elements = l.elements ++ r.elements := by
  cases l with
  | empty => rfl
  | node x s t =>
    have hr := elements_extractMin r
    rw [join]
    cases h : r.extractMin? with
    | none => rw [h] at hr; simp [show r.elements = [] from hr]
    | some p =>
      rcases p with ⟨m, u⟩
      rw [h] at hr
      simp [elements, show r.elements = m :: u.elements from hr]

theorem minimum_eq_head (t : Tree α) : t.minimum? = t.elements.head? := by
  induction t with
  | empty => rfl
  | node x l r il _ =>
    cases l with
    | empty => rfl
    | node y u v =>
      rw [minimum?, il]
      have h : (node y u v).elements.head? ≠ none := by simp [elements]
      change (node y u v).elements.head? = ((node y u v).elements ++ x :: r.elements).head?
      rw [List.head?_append]
      cases e : (node y u v).elements.head? with
      | none => exact (h e).elim
      | some => rfl

theorem elements_fromSorted (xs : List α) : (fromSorted xs).elements = xs := by
  fun_induction fromSorted xs
  · rename_i ys h
    exact (List.length_eq_zero_iff.mp h).symm
  · rename_i ys h n hd
    have := List.drop_eq_nil_iff.mp hd
    omega
  · rename_i ys _ n x zs hd il ir
    rw [elements, il, ir, ← hd, List.take_append_drop]

/-- No tree with at least as many keys is shorter than the median split. -/
theorem height_fromSorted_le (xs : List α) (t : Tree α) (size : xs.length ≤ t.elements.length) :
    (fromSorted xs).height ≤ t.height := by
  fun_induction fromSorted xs generalizing t with
  | case1 xs h => rw [height]; exact Nat.zero_le _
  | case2 xs h n hd =>
    have := List.drop_eq_nil_iff.mp hd
    omega
  | case3 xs h n x ys hd il ir =>
    rw [height]
    have hn := congrArg List.length hd
    rw [List.length_drop, List.length_cons] at hn
    cases t with
    | empty => simp [elements] at size; subst xs; contradiction
    | node a l r =>
      simp only [elements, List.length_append, List.length_cons] at size
      rw [height]
      apply Nat.add_le_add_left
      apply Nat.max_le.mpr
      by_cases hl : l.elements.length ≤ r.elements.length
      · exact ⟨Nat.le_trans (il r (by rw [List.length_take]; omega)) (Nat.le_max_right _ _),
               Nat.le_trans (ir r (by omega)) (Nat.le_max_right _ _)⟩
      · exact ⟨Nat.le_trans (il l (by rw [List.length_take]; omega)) (Nat.le_max_left _ _),
               Nat.le_trans (ir l (by omega)) (Nat.le_max_left _ _)⟩

/-! ## 4. Invariant preservation and search -/

section Ordered

variable [LT α] [DecidableLT α] [LE α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
variable {t : Tree α}

theorem valid_iff_sorted (t : Tree α) :
    t.Valid ↔ t.elements.Pairwise (· < ·) := by
  induction t with
  | empty => exact ⟨fun _ => .nil, fun _ => valid_empty⟩
  | node x l r il ir =>
    rw [valid_node, il, ir, elements, List.pairwise_append, List.pairwise_cons]
    constructor
    · rintro ⟨hl, hr, left, right⟩
      refine ⟨hl, ⟨right, hr⟩, ?_⟩
      intro a ha b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact left a ha
      · exact Std.lt_of_lt_of_le (left a ha) (Std.le_of_lt (right b hb))
    · rintro ⟨hl, ⟨right, hr⟩, both⟩
      exact ⟨hl, hr, fun a ha => both a ha x (.head _), right⟩

theorem valid_fromSorted {xs : List α} (h : xs.Pairwise (· < ·)) :
    (fromSorted xs).Valid :=
  (valid_iff_sorted _).mpr (by rw [elements_fromSorted]; exact h)

theorem minimum_spec {m : α} (ht : t.Valid) (hm : t.minimum? = some m) :
    m ∈ t.elements ∧ ∀ x ∈ t.elements, m ≤ x := by
  rw [minimum_eq_head] at hm
  obtain ⟨xs, he⟩ := List.head?_eq_some_iff.mp hm
  have hs := (valid_iff_sorted t).mp ht
  rw [he] at hs ⊢
  refine ⟨.head _, ?_⟩
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact Std.le_refl _
  · exact Std.le_of_lt ((List.pairwise_cons.mp hs).1 _ hx)

theorem minimum_le_of_mem {x : α} (ht : t.Valid) (hx : x ∈ t.elements) :
    ∃ m, t.minimum? = some m ∧ m ≤ x := by
  cases h : t.minimum? with
  | none =>
    rw [minimum_eq_head, List.head?_eq_none_iff] at h
    rw [h] at hx
    contradiction
  | some m => exact ⟨m, rfl, (minimum_spec ht h).2 _ hx⟩

variable [DecidableEq α]

theorem valid_insert (x : α) (ht : t.Valid) : (insert x t).Valid := by
  induction t with
  | empty => simp [insert, valid_node, valid_empty, elements]
  | node y l r il ir =>
    obtain ⟨hl, hr, left, right⟩ := valid_node.mp ht
    rw [insert]
    split
    · exact ht
    next h =>
      split
      next b =>
        refine valid_node.mpr ⟨il hl, hr, ?_, right⟩
        intro a ha
        rcases (mem_elements_insert x a l).mp ha with rfl | ha
        · exact b
        · exact left a ha
      next b =>
        refine valid_node.mpr ⟨hl, ir hr, left, ?_⟩
        intro a ha
        rcases (mem_elements_insert x a r).mp ha with rfl | ha
        · exact Std.lt_of_le_of_ne (Std.not_lt.mp b) (Ne.symm h)
        · exact right a ha

theorem valid_ofList (xs : List α) : (ofList xs).Valid := by
  induction xs with
  | nil => exact valid_empty
  | cons x _ ih => exact valid_insert x ih

theorem contains_iff_mem (x : α) (ht : t.Valid) :
    contains x t = true ↔ x ∈ t.elements := by
  induction t with
  | empty => simp [elements]
  | node y l r il ir =>
    obtain ⟨hl, hr, left, right⟩ := valid_node.mp ht
    simp only [contains, elements, List.mem_append, List.mem_cons]
    by_cases h : x = y
    · simp [h]
    · by_cases b : x < y
      · have hx : x ∉ r.elements := fun k =>
          Std.not_lt.mpr (Std.le_of_lt b) (right x k)
        simp [h, b, il hl, hx]
      · have hx : x ∉ l.elements := fun k => b (left x k)
        simp [h, b, ir hr, hx]

/-- Search-tree deletion has the exact effect of filtering the inorder traversal. -/
theorem elements_erase (x : α) (ht : t.Valid) :
    (erase x t).elements = t.elements.filter (fun y => decide (y ≠ x)) := by
  induction t with
  | empty => rfl
  | node y l r il ir =>
    obtain ⟨hl, hr, left, right⟩ := valid_node.mp ht
    have unchanged (xs : List α) (hn : x ∉ xs) :
        xs.filter (fun z => decide (z ≠ x)) = xs :=
      List.filter_eq_self.mpr fun z hz => decide_eq_true (by intro h; exact hn (h ▸ hz))
    rw [erase, elements, List.filter_append, List.filter_cons]
    by_cases h : x = y
    · subst y
      have nl : x ∉ l.elements := fun h => Std.not_lt.mpr (Std.le_refl _) (left x h)
      have nr : x ∉ r.elements := fun h => Std.not_lt.mpr (Std.le_refl _) (right x h)
      rw [unchanged _ nl, unchanged _ nr]
      simp [elements_join]
    · by_cases b : x < y
      · have nr : x ∉ r.elements := fun k =>
          Std.not_lt.mpr (Std.le_of_lt b) (right x k)
        rw [unchanged _ nr]
        simp [h, Ne.symm h, b, elements, il hl]
      · have nl : x ∉ l.elements := fun k => b (left x k)
        rw [unchanged _ nl]
        simp [h, Ne.symm h, b, elements, ir hr]

theorem valid_erase (x : α) (ht : t.Valid) : (erase x t).Valid := by
  apply (valid_iff_sorted _).mpr
  rw [elements_erase x ht]
  exact ((valid_iff_sorted _).mp ht).filter _

theorem contains_erase (x y : α) (ht : t.Valid) :
    contains y (erase x t) = true ↔ contains y t = true ∧ y ≠ x := by
  rw [contains_iff_mem y (valid_erase x ht), elements_erase x ht, List.mem_filter,
    contains_iff_mem y ht, decide_eq_true_eq]

end Ordered

/-! ## 5. The reference result is a merge sort of the distinct input keys -/

theorem dedup_spec [DecidableEq α] (xs : List α) :
    xs.eraseDups.Nodup ∧ ∀ x, x ∈ xs.eraseDups ↔ x ∈ xs := by
  cases xs with
  | nil => simp
  | cons a xs =>
    rw [List.eraseDups_cons]
    obtain ⟨nd, mem⟩ := dedup_spec (xs.filter fun b => !b == a)
    constructor
    · rw [List.nodup_cons]
      refine ⟨?_, nd⟩
      simp [mem]
    · intro x
      simp only [List.mem_cons, mem, List.mem_filter]
      by_cases h : x = a <;> simp [h]
termination_by xs.length
decreasing_by
  exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem mem_elements_ofList [LT α] [DecidableLT α] [DecidableEq α]
    (x : α) (xs : List α) : x ∈ (ofList xs).elements ↔ x ∈ xs := by
  induction xs with
  | nil => simp [ofList, elements]
  | cons y ys ih =>
    change x ∈ (insert y (ofList ys)).elements ↔ _
    rw [mem_elements_insert, ih, List.mem_cons]

section Sorted

variable [LT α] [LE α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]

/-- A strictly increasing list is determined by the set of its elements. -/
theorem sorted_unique [DecidableEq α] {xs ys : List α} (hx : xs.Pairwise (· < ·))
    (hy : ys.Pairwise (· < ·)) (mem : ∀ a, a ∈ xs ↔ a ∈ ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => exact False.elim (List.not_mem_nil ((mem y).mpr (.head _)))
  | cons x xs ih =>
    cases ys with
    | nil => exact False.elim (List.not_mem_nil ((mem x).mp (.head _)))
    | cons y ys =>
      obtain ⟨xb, hx⟩ := List.pairwise_cons.mp hx
      obtain ⟨yb, hyTail⟩ := List.pairwise_cons.mp hy
      have eq : x = y := by
        by_cases h : x = y
        · exact h
        have hxy := (List.mem_cons.mp ((mem x).mp (.head _))).resolve_left h
        have hyx := (List.mem_cons.mp ((mem y).mpr (.head _))).resolve_left (Ne.symm h)
        exact False.elim (Std.not_lt.mpr (Std.le_of_lt (xb y hyx)) (yb x hxy))
      subst y
      apply congrArg (List.cons x)
      apply ih hx hyTail
      intro a
      by_cases h : a = x
      · subst a
        have nx : x ∉ xs := fun h => Std.not_lt.mpr (Std.le_refl _) (xb x h)
        have ny : x ∉ ys := fun h => Std.not_lt.mpr (Std.le_refl _) (yb x h)
        simp [nx, ny]
      · simpa [h] using mem a

variable [DecidableLE α] [DecidableEq α]

def sortedDistinct (xs : List α) : List α :=
  xs.eraseDups.mergeSort (fun a b => decide (a ≤ b))

omit [LT α] [Std.LawfulOrderLT α] [DecidableEq α] in
theorem mergeSort_order (xs : List α) :
    (xs.mergeSort (fun a b => decide (a ≤ b))).Pairwise (· ≤ ·) := by
  let cmp := fun a b : α => decide (a ≤ b)
  have trans : ∀ a b c, cmp a b = true → cmp b c = true → cmp a c = true := by
    intro a b c h k
    exact decide_eq_true (Std.le_trans (of_decide_eq_true h) (of_decide_eq_true k))
  have total : ∀ a b, (cmp a b || cmp b a) = true := by
    intro a b
    simpa [cmp] using (Std.le_total (a := a) (b := b))
  exact (List.sorted_mergeSort trans total xs).imp fun h => of_decide_eq_true h

theorem sortedDistinct_strict (xs : List α) : (sortedDistinct xs).Pairwise (· < ·) := by
  let cmp := fun a b : α => decide (a ≤ b)
  have hs := mergeSort_order xs.eraseDups
  have nd := (List.mergeSort_perm xs.eraseDups cmp).symm.nodup (dedup_spec xs).1
  exact (hs.and nd).imp fun h => Std.lt_of_le_of_ne h.1 h.2

theorem elements_ofList [DecidableLT α] (xs : List α) :
    (ofList xs).elements = sortedDistinct xs := by
  apply sorted_unique ((valid_iff_sorted _).mp (valid_ofList xs)) (sortedDistinct_strict xs)
  intro x
  rw [mem_elements_ofList, sortedDistinct, List.mem_mergeSort, (dedup_spec xs).2]

/-- Adjacent comparisons suffice to test strict order. -/
def ordered [DecidableLT α] : List α → Bool
  | [] | [_] => true
  | a :: b :: xs => decide (a < b) && ordered (b :: xs)

omit [DecidableLE α] [DecidableEq α] in
theorem ordered_iff [DecidableLT α] (xs : List α) :
    ordered xs = true ↔ xs.Pairwise (· < ·) := by
  induction xs with
  | nil => simp [ordered]
  | cons a xs ih =>
    cases xs with
    | nil => simp [ordered]
    | cons b ys =>
      rw [ordered, Bool.and_eq_true, decide_eq_true_eq, ih, List.pairwise_cons (a := a)]
      constructor
      · rintro ⟨hab, hs⟩
        refine ⟨?_, hs⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hab
        · exact Std.lt_of_lt_of_le hab (Std.le_of_lt ((List.pairwise_cons.mp hs).1 _ hy))
      · rintro ⟨h, hs⟩
        exact ⟨h b (.head _), hs⟩

theorem ordered_sortedDistinct [DecidableLT α] (xs : List α) :
    ordered (sortedDistinct xs) = true :=
  (ordered_iff _).mpr (sortedDistinct_strict xs)

end Sorted

theorem dedup_sublist [DecidableEq α] (xs : List α) : xs.eraseDups.Sublist xs := by
  cases xs with
  | nil => exact .slnil
  | cons a xs =>
    rw [List.eraseDups_cons]
    exact .cons₂ _ ((dedup_sublist (xs.filter fun b => !b == a)).trans List.filter_sublist)
termination_by xs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

/-- Pure part of the sorted-list generator, including the empty branch. -/
def generatedList (emptyCase : Bool) (n : Int) (xs : List Int) : List Int :=
  if emptyCase then [] else
    let ys := xs.mergeSort (fun a b => decide (a ≤ b))
    (min n (ys.head?.getD n) :: ys).eraseDups

theorem generatedList_ordered (emptyCase : Bool) (n : Int) (xs : List Int) :
    ordered (generatedList emptyCase n xs) = true := by
  apply (ordered_iff _).mpr
  unfold generatedList
  split
  · exact .nil
  let ys := xs.mergeSort (fun a b => decide (a ≤ b))
  let zs := min n (ys.head?.getD n) :: ys
  have hs : ys.Pairwise (· ≤ ·) := mergeSort_order xs
  have hzs : zs.Pairwise (· ≤ ·) := by
    refine List.pairwise_cons.mpr ⟨?_, hs⟩
    intro x hx
    cases h : ys with
    | nil => rw [h] at hx; contradiction
    | cons a as =>
      rw [h] at hx hs
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Int.min_le_right _ _
      · exact Int.le_trans (Int.min_le_right _ _) ((List.pairwise_cons.mp hs).1 _ hx)
  have hd := hzs.sublist (dedup_sublist zs)
  exact (hd.and (dedup_spec zs).1).imp fun h => Std.lt_of_le_of_ne h.1 h.2

/-- The two examples in §2.1, with an explicit result for unknown indices. -/
def exampleTree? : Nat → Option (Tree Int)
  | 1 => some (ofList [5, 2, 6, 4, 8, 3, 9].reverse)
  | 2 => some (ofList [5, 2, 4, 3, 8, 6, 7, 10, 9, 11].reverse)
  | _ => none

end Tree
end Topic19
