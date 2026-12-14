import Sets

open Topic17

variable {α : Type} [DecidableEq α]
example : SetLaws (DuplicateSet.ops (α := α)) := DuplicateSet.laws
example : SetLaws (DistinctSet.ops (α := α)) := DistinctSet.laws
example (xs : List α) : (DistinctSet.ops.ofList xs).items.Nodup :=
  (DistinctSet.ops.ofList xs).nodup

variable [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
variable [DecidableLE α] [DecidableLT α]
example : SetLaws (OrderedSet.ops (α := α)) := OrderedSet.laws
example (xs : List α) : (OrderedSet.ops.ofList xs).items.Pairwise (· < ·) :=
  (OrderedSet.ops.ofList xs).sorted
example (s : OrderedSet α) (x y : α) :
    OrderedSet.erase x (OrderedSet.insert y s) =
      (if x = y then OrderedSet.erase x s else OrderedSet.insert y (OrderedSet.erase x s)) :=
  (OrderedSet.equal_iff_eq _ _).mp (OrderedSet.laws.erase_insert x y s)

#print axioms SetModel.laws
#print axioms SetModel.mem_ofList
#print axioms SetModel.contains_ofList
#print axioms subset_iff
#print axioms sameMembers_iff
#print axioms DuplicateSet.model
#print axioms DuplicateSet.laws
#print axioms DistinctSet.model
#print axioms DistinctSet.laws
#print axioms OrderedSet.equal_iff_eq
#print axioms OrderedSet.lt_ne
#print axioms OrderedSet.nodup
#print axioms OrderedSet.head_le
#print axioms OrderedSet.canonical
#print axioms OrderedSet.mem_add
#print axioms OrderedSet.sorted_add
#print axioms OrderedSet.remove_eq_filter
#print axioms OrderedSet.mem_prefix
#print axioms OrderedSet.model
#print axioms OrderedSet.laws
#print axioms Cost.search_bound
#print axioms Cost.inclusion_bound
#print axioms Cost.unorderedEq_bound
#print axioms Cost.orderedEq_bound
