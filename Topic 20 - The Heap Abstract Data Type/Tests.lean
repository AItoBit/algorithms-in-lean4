import Heaps

open Topic20

private def h1 := Heap.ofList [6, 1, 4, 8]
private def h1' := Heap.ofList [6, 8, 4, 1]
private def h2 := Heap.ofList [7, 5]
private def h3 := Heap.merge h1 h2

#guard h1.rank == 2 && h2.rank == 1
#guard h1.items == [1, 4, 8, 6]
#guard h1'.items == [1, 4, 6, 8]
#guard h1.same? h1' && decide (h1 ≠ h1')
#guard (Heap.make 0 h1 h2).items == [0, 1, 4, 8, 6, 5, 7]
#guard (h1.insert 3).items == [1, 4, 8, 3, 6]
#guard h3.items == [1, 5, 7, 6, 4, 8]
#guard h1.valid && h2.valid && h3.valid
#guard !(Heap.node 3 5 (.singleton 2) .empty).valid
#guard (Heap.node 3 5 .empty .empty).valid
#guard h1.minimum? == some 1
#guard h1.rest?.map Heap.items == some [4, 8, 6]
#guard (Heap.empty : Heap Nat).minimum?.isNone && (Heap.empty : Heap Nat).rest?.isNone
#guard (Heap.ofList [2, 1, 2, 1]).eraseMin.same? (Heap.ofList [1, 2, 2])
#guard !(Heap.ofList [1, 2, 2]).same? (Heap.ofList [1, 2])

private def q1 := PriorityQueue.ofList [3, 1, 7, 2, 9]

#guard q1.valid && !q1.isEmpty && q1.first? == some 1
#guard q1.heap.items == [1, 2, 9, 7, 3]
#guard (q1.insert 5).heap.items == [1, 2, 9, 7, 3, 5]
#guard q1.rest?.map (fun q => q.heap.items) == some [2, 9, 3, 7]
#guard (PriorityQueue.empty : PriorityQueue Nat).rest?.isNone

/-- Check the actual extraction order against an independent sort. The
fuel limit makes an erroneously non-shrinking implementation fail safely. -/
private def drainsTo : List Int → Heap Int → Bool
  | [], m => m.isEmpty && m.minimum?.isNone && m.rest?.isNone
  | x :: xs, m =>
    m.valid && m.rank == m.shortest && m.rank == m.spine &&
    m.minimum? == some x &&
    match m.rest? with
    | none => false
    | some r => drainsTo xs r

private def checkHeap (xs ys : List Int) (x y : Int) : Bool :=
  let m := Heap.ofList xs
  let n := Heap.ofList ys
  let t := m.insert x
  let expected := match m.minimum? with
    | none => m
    | some z => if x ≤ z then m else m.eraseMin.insert x
  m.valid && m.items.isPerm xs && !t.isEmpty && t.valid &&
    t.eraseMin.same? expected && t.eraseMin.valid &&
    drainsTo xs.mergeSort m && drainsTo (x :: xs).mergeSort t &&
    drainsTo (xs ++ ys).mergeSort (m.merge n) &&
    drainsTo (y :: x :: xs).mergeSort (t.insert y)

private def checkQueue (xs : List Int) (a b : Int) : Bool :=
  let q := PriorityQueue.ofList xs
  let x := min a b
  let y := max a b
  let t := q.insert x
  let u := t.insert y
  let single := PriorityQueue.insert x .empty
  q.valid && u.same? ((q.insert y).insert x) && u.first? == t.first? &&
    single.first? == some x && single.rest?.map PriorityQueue.isEmpty == some true &&
    !t.isEmpty && (PriorityQueue.empty : PriorityQueue Int).isEmpty &&
    u.eraseMin.same? (t.eraseMin.insert y) &&
    drainsTo (x :: y :: xs).mergeSort u.heap

private def drawInt : IO Int := do
  return Int.ofNat (← IO.rand 0 20) - 10

private def drawList : IO (List Int) := do
  (List.range (← IO.rand 0 35)).mapM fun _ => drawInt

def main : IO Unit := do
  IO.setRandSeed 20
  for i in [:100] do
    let xs ← drawList
    let ys ← drawList
    let x ← drawInt
    let y ← drawInt
    unless checkHeap xs ys x y && checkQueue xs x y do
      throw <| IO.userError s!"Case {i} failed for xs = {xs}, ys = {ys}, x = {x}, y = {y}"
  IO.println s!"Merged preorder {h3.items}, minimum {h3.minimum?}"
  IO.println "Passed 100 leftist heap and priority queue cases (seed 20)."
