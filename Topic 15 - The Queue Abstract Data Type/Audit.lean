import Queues

open Topic15

variable {α : Type}

example : QueueLaws (ListQueue.ops (α := α)) Eq := ListQueue.laws
example : QueueLaws (TwoListQueue.ops (α := α)) TwoListQueue.Same := TwoListQueue.laws
example (xs : List α) : (TwoListQueue.ops.ofList xs).valid = true :=
  TwoListQueue.laws.valid_ofList xs
example (xs : List α) : (ListQueue.ops.ofList xs).valid = true :=
  ListQueue.laws.valid_ofList xs

#print axioms QueueLaws.valid_ofList
#print axioms ListQueue.laws
#print axioms TwoListQueue.equal_iff
#print axioms TwoListQueue.valid_iff
#print axioms TwoListQueue.valid_normalize
#print axioms TwoListQueue.contents_normalize
#print axioms TwoListQueue.valid_enqueue
#print axioms TwoListQueue.contents_enqueue
#print axioms TwoListQueue.contents_front
#print axioms TwoListQueue.contents_dequeue
#print axioms TwoListQueue.contents_isEmpty
#print axioms TwoListQueue.nonempty_enqueue
#print axioms TwoListQueue.rotate_enqueue
#print axioms TwoListQueue.laws
#print axioms generated_contents
#print axioms generated_order
