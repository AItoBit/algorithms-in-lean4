import SearchTrees

open Topic19 Topic19.Tree

variable {α : Type} [LT α] [DecidableLT α] [LE α] [DecidableLE α]
  [DecidableEq α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
variable (t : Tree α) (x y : α) (xs : List α)

example : (Tree.empty : Tree α).valid = true := valid_empty
example (h : t.Valid) : (t.insert x).Valid := valid_insert x h
example : t.insert x ≠ .empty := insert_ne_empty x t
example : (t.insert x).contains x = true := contains_insert_self x t
example : Tree.empty.contains x = false := contains_empty x
example : (t.insert x).contains y = (decide (x = y) || t.contains y) := contains_insert x y t
example (h : t.Valid) : (t.erase x).Valid := valid_erase x h
example : (t.insert x).erase x = t.erase x := erase_insert x t
example : (ofList xs).Valid := valid_ofList xs
example : (ofList xs).elements = xs.eraseDups.mergeSort (fun a b => decide (a ≤ b)) :=
  elements_ofList xs
example (h : t.Valid) : t.contains x = true ↔ x ∈ t.elements := contains_iff_mem x h
example (h : t.Valid) (hx : x ∈ t.elements) : ∃ m, t.minimum? = some m ∧ m ≤ x :=
  minimum_le_of_mem h hx
example (h : xs.Pairwise (· < ·)) : (fromSorted xs).Valid := valid_fromSorted h
example : (fromSorted xs).elements = xs := elements_fromSorted xs
example (h : t.elements = xs) : (fromSorted xs).height ≤ t.height :=
  height_fromSorted_le xs t (by rw [h]; exact Nat.le_refl _)

#print axioms Topic19.Tree.valid_empty
#print axioms Topic19.Tree.valid_node
#print axioms Topic19.Tree.contains_empty
#print axioms Topic19.Tree.insert_ne_empty
#print axioms Topic19.Tree.erase_insert
#print axioms Topic19.Tree.contains_insert
#print axioms Topic19.Tree.contains_insert_self
#print axioms Topic19.Tree.mem_elements_insert
#print axioms Topic19.Tree.elements_extractMin
#print axioms Topic19.Tree.elements_join
#print axioms Topic19.Tree.minimum_eq_head
#print axioms Topic19.Tree.elements_fromSorted
#print axioms Topic19.Tree.height_fromSorted_le
#print axioms Topic19.Tree.valid_iff_sorted
#print axioms Topic19.Tree.valid_fromSorted
#print axioms Topic19.Tree.minimum_spec
#print axioms Topic19.Tree.minimum_le_of_mem
#print axioms Topic19.Tree.valid_insert
#print axioms Topic19.Tree.valid_ofList
#print axioms Topic19.Tree.contains_iff_mem
#print axioms Topic19.Tree.elements_erase
#print axioms Topic19.Tree.valid_erase
#print axioms Topic19.Tree.contains_erase
#print axioms Topic19.Tree.dedup_spec
#print axioms Topic19.Tree.mem_elements_ofList
#print axioms Topic19.Tree.sorted_unique
#print axioms Topic19.Tree.mergeSort_order
#print axioms Topic19.Tree.sortedDistinct_strict
#print axioms Topic19.Tree.elements_ofList
#print axioms Topic19.Tree.ordered_iff
#print axioms Topic19.Tree.ordered_sortedDistinct
#print axioms Topic19.Tree.dedup_sublist
#print axioms Topic19.Tree.generatedList_ordered
