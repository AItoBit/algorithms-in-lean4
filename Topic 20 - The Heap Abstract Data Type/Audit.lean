import Heaps

open Topic20

variable {α : Type} [LE α] [DecidableLE α] [Std.IsLinearOrder α]
variable (x y : α) (m r : Heap α) (q : PriorityQueue α) (xs : List α)

-- The generator and the eight heap properties from §§1.2 and 3.
example : (Heap.ofList xs).valid = true := Heap.valid_ofList xs
example : (Heap.ofList (x :: xs)).valid = true ∧ (Heap.ofList (x :: xs)).isEmpty = false :=
  Heap.nonempty_ofList x xs
example : (Heap.empty : Heap α).isEmpty = true := Heap.isEmpty_empty
example (ok : m.valid = true) : (m.insert x).valid = true := Heap.valid_insert x ok
example : (m.insert x).isEmpty = false := Heap.isEmpty_insert x m
example (ok : m.valid = true) (ne : m.isEmpty = false) :
    ∃ r, m.rest? = some r ∧ r.valid = true := Heap.valid_rest ok ne
example : (Heap.insert x .empty).rest? = some .empty := Heap.rest_insert_empty x
example (hy : m.minimum? = some y) (h : x ≤ y) :
    (m.insert x).rest? = some m := Heap.rest_insert_le hy h
example [LT α] [Std.LawfulOrderLT α] (hy : m.minimum? = some y) (h : y < x) :
    ∃ r s, m.rest? = some r ∧ (m.insert x).rest? = some s ∧ s.Same (r.insert x) :=
  Heap.rest_insert_gt hy h
example (ok : m.valid = true) (hx : m.minimum? = some x)
    (hr : m.rest? = some r) (hy : r.minimum? = some y) :
    x ≤ y := Heap.minimum_le_next ok hx hr hy

-- The seven priority queue laws of Topic 16 for the wrapper in §4.
example : ((q.insert y).insert x).Same ((q.insert x).insert y) :=
  PriorityQueue.insert_comm x y q
example : (PriorityQueue.insert x .empty).first? = some x :=
  PriorityQueue.first_insert_empty x
example (h : x ≤ y) : ((q.insert x).insert y).first? = (q.insert x).first? :=
  PriorityQueue.first_insert h q
example : (PriorityQueue.insert x .empty).rest? = some .empty :=
  PriorityQueue.rest_insert_empty x
example (h : x ≤ y) :
    ∃ r s, (q.insert x).rest? = some r ∧ ((q.insert x).insert y).rest? = some s ∧
      s.Same (r.insert y) := PriorityQueue.rest_insert h q
example : (PriorityQueue.empty : PriorityQueue α).isEmpty = true := PriorityQueue.isEmpty_empty
example : (q.insert x).isEmpty = false := PriorityQueue.isEmpty_insert x q

#print axioms Topic20.Heap.same_iff
#print axioms Topic20.Heap.rank_correct
#print axioms Topic20.Heap.leftist_make
#print axioms Topic20.Heap.items_make
#print axioms Topic20.Heap.minimum_make
#print axioms Topic20.Heap.isEmpty_empty
#print axioms Topic20.Heap.minimum_empty
#print axioms Topic20.Heap.valid_node
#print axioms Topic20.Heap.valid_make
#print axioms Topic20.Heap.rest_empty
#print axioms Topic20.Heap.merge_empty_left
#print axioms Topic20.Heap.merge_empty_right
#print axioms Topic20.Heap.leftist_merge
#print axioms Topic20.Heap.lowerBound_merge
#print axioms Topic20.Heap.items_merge
#print axioms Topic20.Heap.items_insert
#print axioms Topic20.Heap.items_ofList
#print axioms Topic20.Heap.items_eraseMin
#print axioms Topic20.Heap.insert_comm
#print axioms Topic20.Heap.leftist_insert
#print axioms Topic20.Heap.leftist_ofList
#print axioms Topic20.Heap.leftist_eraseMin
#print axioms Topic20.Heap.insert_empty
#print axioms Topic20.Heap.insert_node
#print axioms Topic20.Heap.isEmpty_insert
#print axioms Topic20.Heap.minimum_insert_node
#print axioms Topic20.Heap.rest_insert
#print axioms Topic20.Heap.rest_insert_empty
#print axioms Topic20.Heap.rest_insert_le
#print axioms Topic20.Heap.valid_merge
#print axioms Topic20.Heap.valid_insert
#print axioms Topic20.Heap.valid_ofList
#print axioms Topic20.Heap.nonempty_ofList
#print axioms Topic20.Heap.valid_eraseMin
#print axioms Topic20.Heap.valid_rest
#print axioms Topic20.Heap.lowerBound_all
#print axioms Topic20.Heap.minimum_is_least
#print axioms Topic20.Heap.minimum_le_next
#print axioms Topic20.Heap.minimum_insert_le
#print axioms Topic20.Heap.minimum_insert_ge
#print axioms Topic20.Heap.eraseMin_insert_ge
#print axioms Topic20.Heap.rest_insert_gt
#print axioms Topic20.PriorityQueue.same_iff
#print axioms Topic20.PriorityQueue.valid_all
#print axioms Topic20.PriorityQueue.isEmpty_empty
#print axioms Topic20.PriorityQueue.first_empty
#print axioms Topic20.PriorityQueue.heap_ofList
#print axioms Topic20.PriorityQueue.valid_ofList
#print axioms Topic20.PriorityQueue.insert_comm
#print axioms Topic20.PriorityQueue.isEmpty_insert
#print axioms Topic20.PriorityQueue.first_insert_empty
#print axioms Topic20.PriorityQueue.first_insert
#print axioms Topic20.PriorityQueue.rest_empty
#print axioms Topic20.PriorityQueue.rest_insert_some
#print axioms Topic20.PriorityQueue.rest_insert_empty
#print axioms Topic20.PriorityQueue.rest_insert
