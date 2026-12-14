import PriorityQueues

open Topic16

variable {α : Type} [LE α] [DecidableLE α] [Std.IsLinearOrder α]
variable (x y : α) (q : PriorityQueue α) (xs : List α)

-- The seven equations from §1.2 and the generator guarantee from §3.2.
example : (q.insert y).insert x = (q.insert x).insert y :=
  PriorityQueue.insert_comm x y q

example : (PriorityQueue.insert x .empty).first? = some x :=
  PriorityQueue.first_insert_empty x

example (h : x ≤ y) : ((q.insert x).insert y).first? = (q.insert x).first? :=
  PriorityQueue.first_insert h q

example : (PriorityQueue.insert x .empty).rest? = some .empty :=
  PriorityQueue.rest_insert_empty x

example (h : x ≤ y) :
    ((q.insert x).insert y).rest? = (q.insert x).rest?.map (PriorityQueue.insert y) :=
  PriorityQueue.rest_insert h q

example : (PriorityQueue.empty : PriorityQueue α).isEmpty = true :=
  PriorityQueue.isEmpty_empty

example : (q.insert x).isEmpty = false := PriorityQueue.isEmpty_insert x q

example : (PriorityQueue.ofList xs).valid = true := PriorityQueue.valid_ofList xs

#print axioms Topic16.PriorityQueue.first_empty
#print axioms Topic16.PriorityQueue.rest_empty
#print axioms Topic16.PriorityQueue.isEmpty_empty
#print axioms Topic16.PriorityQueue.ins_after
#print axioms Topic16.PriorityQueue.ins_before
#print axioms Topic16.PriorityQueue.first_insert_empty
#print axioms Topic16.PriorityQueue.rest_insert_empty
#print axioms Topic16.PriorityQueue.isEmpty_insert
#print axioms Topic16.PriorityQueue.ins_perm
#print axioms Topic16.PriorityQueue.ofList_perm
#print axioms Topic16.PriorityQueue.ins_front
#print axioms Topic16.PriorityQueue.first_insert
#print axioms Topic16.PriorityQueue.rest_insert
#print axioms Topic16.PriorityQueue.ins_comm_of_not_le
#print axioms Topic16.PriorityQueue.insert_comm
#print axioms Topic16.PriorityQueue.ordered_cons
#print axioms Topic16.PriorityQueue.valid_iff
#print axioms Topic16.PriorityQueue.first_is_minimum
#print axioms Topic16.PriorityQueue.ins_lower_bound
#print axioms Topic16.PriorityQueue.valid_insert
#print axioms Topic16.PriorityQueue.valid_rest
#print axioms Topic16.PriorityQueue.valid_empty
#print axioms Topic16.PriorityQueue.valid_ofList
