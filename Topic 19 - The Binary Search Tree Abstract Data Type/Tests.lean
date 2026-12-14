import SearchTrees

open Topic19 Topic19.Tree

private def first : Tree Int := (exampleTree? 1).getD .empty
private def second : Tree Int := (exampleTree? 2).getD .empty

#guard (exampleTree? 3).isNone
#guard toString (Tree.empty : Tree Int) == " -"
#guard toString first == " (5 (2 - (4 (3 - -) -)) (6 - (8 - (9 - -))))"
#guard toString second == " (5 (2 - (4 (3 - -) -)) (8 (6 - (7 - -)) (10 (9 - -) (11 - -))))"
#guard first.valid && second.valid
#guard first.elements == [2,3,4,5,6,8,9]
#guard second.elements == [2,3,4,5,6,7,8,9,10,11]
#guard first.contains 3 && !first.contains 7
#guard first.minimum? == some 2
#guard (Tree.empty : Tree Int).minimum?.isNone
#guard toString (first.insert 7) == " (5 (2 - (4 (3 - -) -)) (6 - (8 (7 - -) (9 - -))))"
#guard toString (first.erase 3) == " (5 (2 - (4 - -)) (6 - (8 - (9 - -))))"
#guard toString (first.erase 2) == " (5 (4 (3 - -) -) (6 - (8 - (9 - -))))"
#guard toString (first.erase 5) == " (6 (2 - (4 (3 - -) -)) (8 - (9 - -)))"
#guard decide (first.erase 7 = first)
#guard toString (ofList [3,7,2]) == " (2 - (7 (3 - -) -))"
#guard toString (fromSorted [2,3,7]) == " (3 (2 - -) (7 - -))"
#guard (second.erase 5).elements == [2,3,4,6,7,8,9,10,11]
#guard (ofList [4,2,4,1,2,3]).elements == [1,2,3,4]
#guard !(fromSorted [1,1]).valid
#guard !(fromSorted [2,1]).valid
#guard ordered [3,5,9] && !ordered [3,9,5]
#guard !(node 4 (node 2 .empty (node 5 .empty .empty)) .empty).valid

private def drawKey : IO Int := do
  return Int.ofNat (← IO.rand 0 40) - 20

private def drawList : IO (List Int) := do
  (List.range (← IO.rand 0 48)).mapM fun _ => drawKey

/-- The nonempty branch prepends a key no larger than the first sorted key. -/
private def drawOrdered : IO (List Int) := do
  let emptyCase := (← IO.rand 0 4) == 0
  return generatedList emptyCase (← drawKey) (← drawList)

private def checkCase (xs ys : List Int) (x y : Int) : Bool :=
  let t := ofList xs
  let a := t.insert x
  let b := t.erase x
  let s := fromSorted ys
  let expected := sortedDistinct xs
  let balanced := fromSorted expected
  let minOK := match t.minimum? with
    | none => t.elements.isEmpty
    | some m => t.elements.contains m && t.elements.all (fun z => decide (m ≤ z))
  t.valid && a.valid && b.valid && decide (a ≠ .empty) &&
    a.contains x && !Tree.empty.contains x &&
    (a.contains y == (x == y || t.contains y)) &&
    decide (a.erase x = b) && !b.contains x &&
    (b.elements == expected.filter (· != x)) &&
    (t.elements == expected) && (t.contains y == t.elements.contains y) && minOK &&
    ordered ys && s.valid && (s.elements == ys) &&
    balanced.valid && (balanced.elements == expected) && decide (balanced.height ≤ t.height)

def main : IO Unit := do
  IO.setRandSeed 19
  for i in [:100] do
    let xs ← drawList
    let ys ← drawOrdered
    let x ← drawKey
    let y ← drawKey
    unless checkCase xs ys x y do
      throw <| IO.userError s!"Case {i} failed for xs = {xs}, ys = {ys}, x = {x}, y = {y}"
  IO.println s!"Tree before deleting the root{first}"
  IO.println s!"Tree after deleting the root{first.erase 5}"
  IO.println "Passed 100 binary search tree cases (seed 19)."
