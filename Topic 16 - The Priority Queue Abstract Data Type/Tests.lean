import PriorityQueues

open Topic16

private def sample : PriorityQueue Nat := PriorityQueue.ofList [3, 1, 7, 2, 9]

#guard toString sample == "CP [1,2,3,7,9]"
#guard toString (sample.insert 5) == "CP [1,2,3,5,7,9]"
#guard sample.first? == some 1
#guard sample.rest?.map toString == some "CP [2,3,7,9]"
#guard !sample.isEmpty && (PriorityQueue.empty : PriorityQueue Nat).isEmpty
#guard (PriorityQueue.mk [1, 3, 5]).valid
#guard !(PriorityQueue.mk [1, 5, 3]).valid
#guard (PriorityQueue.empty : PriorityQueue Empty).first?.isNone
#guard (PriorityQueue.empty : PriorityQueue Empty).rest?.isNone
#guard (PriorityQueue.ofList [3, 2, 2, 1, 2]).items == [1, 2, 2, 2, 3]
#guard (PriorityQueue.ofList [2, 2]).rest?.map PriorityQueue.items == some [2]
#guard (PriorityQueue.ofList [-2, 5, -1, -1, 2] : PriorityQueue Int).items ==
  [-2, -1, -1, 2, 5]

/-- Test the seven laws, validity and the result against a separate merge sort.
Ordering the two test values exercises the conditional laws on every run. -/
private def checkQueue (xs : List Int) (a b : Int) : Bool :=
  let q := PriorityQueue.ofList xs
  let x := min a b
  let y := max a b
  let singleton := PriorityQueue.insert x .empty
  let left := (q.insert x).insert y
  let right := (q.insert y).insert x
  q.valid && q.items == xs.mergeSort && decide (left = right) &&
    singleton.first? == some x && left.first? == (q.insert x).first? &&
    decide (singleton.rest? = some .empty) &&
    decide (left.rest? = (q.insert x).rest?.map (PriorityQueue.insert y)) &&
    (PriorityQueue.empty : PriorityQueue Int).isEmpty && !(q.insert x).isEmpty &&
    left.valid && left.rest?.map PriorityQueue.valid == some true &&
    left.items == (a :: b :: xs).mergeSort

private def drawInt : IO Int := do
  return Int.ofNat (← IO.rand 0 20) - 10

def main : IO Unit := do
  IO.setRandSeed 16
  for i in [:100] do
    let xs ← (List.range (← IO.rand 0 50)).mapM fun _ => drawInt
    let a ← drawInt
    let b ← drawInt
    unless checkQueue xs a b do
      throw <| IO.userError s!"Case {i} failed for xs = {xs}, a = {a}, b = {b}"
  IO.println s!"{sample}  ->  {sample.insert 5}"
  IO.println "Passed 100 priority queue cases (seed 16)."
