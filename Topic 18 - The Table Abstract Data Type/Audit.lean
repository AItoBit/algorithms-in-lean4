import Tables

open Topic18

variable {K V : Type} [DecidableEq K]

example : TableLaws (FunctionTable.ops (K := K) (V := V)) := FunctionTable.laws
example : TableLaws (AssocTable.ops (K := K) (V := V)) := AssocTable.laws
example [Ix K] [Min K] [Max K] : TableLaws (BoundedArray.ops (K := K) (V := V)) :=
  BoundedArray.laws

-- No key restriction for functions and association lists.
example (t : FunctionTable K V) (i : K) (v : V) :
    FunctionTable.put t i v i = some v :=
  FunctionTable.laws.lookup_self t i v rfl

example (t : AssocTable K V) (i : K) (v : V) :
    (t.put i v).lookup i = some v :=
  AssocTable.laws.lookup_self t i v rfl

example [Ix K] [Min K] [Max K] (t : BoundedArray K V) (i : K) (v : V)
    (h : t.hasIndex i = true) : (t.put i v).lookup i = some v :=
  BoundedArray.laws.lookup_self t i v h

example [Ix K] (t : BoundedArray K V) (i : K) (v : V)
    (h : i ∉ t.indices) : (t.put i v).lookup i = none := by
  rw [BoundedArray.put_outside t i v h, BoundedArray.lookup_outside t i h]

#print axioms Ix.at_idxOf
#print axioms Ix.index_correct
#print axioms Ix.idxOf_ne
#print axioms BoundedArray.lookup_tabulate
#print axioms BoundedArray.histogram_count
#print axioms BoundedArray.fold_count
#print axioms BoundedArray.histogramViaAccum_count
#print axioms TableOps.laws_of_lookup
#print axioms TableLaws.lookup_preinitialized
#print axioms FunctionTable.laws
#print axioms AssocTable.find_update
#print axioms AssocTable.lookup_fromList
#print axioms AssocTable.laws
#print axioms AssocTable.update_commute_perm
#print axioms AssocTable.update_overwrite
#print axioms AssocTable.generated_unique
#print axioms AssocTable.update_keys
#print axioms AssocTable.update_unique
#print axioms AssocTable.samePairs_iff_perm
#print axioms AssocTable.UniqueKeys.nodup
#print axioms AssocTable.samePairs_commute
#print axioms AssocTable.samePairs_overwrite
#print axioms BoundedArray.put_outside
#print axioms BoundedArray.lookup_outside
#print axioms BoundedArray.lookup_put
#print axioms BoundedArray.put_overwrite
#print axioms BoundedArray.put_commute
#print axioms BoundedArray.laws
