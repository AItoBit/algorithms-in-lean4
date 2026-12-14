import Sets

open Topic17

/- The examples in §2 preserve the different representation orders. -/
private def input : List Nat := [2,5,1,3,7,5,3,2,1,9,0]
private def raw := DuplicateSet.ops.ofList input
private def unique := DistinctSet.ops.ofList input
private def ordered := OrderedSet.ops.ofList input

#guard toString raw == "{2,5,1,3,7,5,3,2,1,9,0}"
#guard toString unique == "{7,5,3,2,1,9,0}"
#guard toString ordered == "{0,1,2,3,5,7,9}"
#guard toString (DuplicateSet.empty : DuplicateSet Nat) == "{}"
#guard toString (DistinctSet.empty : DistinctSet Nat) == "{}"
#guard toString (OrderedSet.empty : OrderedSet Nat) == "{}"
#guard toString (raw.insert 5) == "{5,2,5,1,3,7,5,3,2,1,9,0}"
#guard toString (raw.erase 3) == "{2,5,1,7,5,2,1,9,0}"
#guard toString (unique.insert 5) == toString unique
#guard toString (unique.insert 4) == "{4,7,5,3,2,1,9,0}"
#guard toString (unique.erase 3) == "{7,5,2,1,9,0}"
#guard unique.erase 12 == unique
#guard ordered.insert 5 == ordered
#guard toString (ordered.insert 4) == "{0,1,2,3,4,5,7,9}"
#guard toString (ordered.erase 3) == "{0,1,2,5,7,9}"
#guard ordered.erase 4 == ordered
#guard subset [1,3,2,1] [3,1,3,2]
#guard !subset [1,3,4,1] [3,1,3,2]
#guard (DuplicateSet.mk [1,3,2,1]) == (DuplicateSet.mk [3,1,3,2])
#guard DistinctSet.ops.ofList [3,2,1] == DistinctSet.ops.ofList [1,3,2]
#guard OrderedSet.ops.ofList [3,2,1] == OrderedSet.ops.ofList [1,3,2]
#guard ordered.contains 3 && !ordered.contains 4

/-- Exercise the eight §3.3 properties and compare against input membership. -/
private def checkSet {S : Type} (o : SetOps Int S) (xs : List Int) (x y : Int) : Bool :=
  let s := o.ofList xs
  let sx := o.insert x s
  let sy := o.insert y s
  let erased := o.erase x s
  o.equal (o.insert x sx) sx &&
  o.equal (o.insert x sy) (o.insert y sx) &&
  !o.contains x o.empty &&
  (o.contains y sx == (x == y || o.contains y s)) &&
  o.equal (o.erase x o.empty) o.empty &&
  o.equal (o.erase x sy) (if x == y then erased else o.insert y erased) &&
  o.isEmpty o.empty && !o.isEmpty sx &&
  (o.contains y s == xs.contains y) && !o.contains x erased

private def drawInt : IO Int := do
  return Int.ofNat (← IO.rand 0 20) - 10

def main : IO Unit := do
  IO.setRandSeed 17
  for i in [:100] do
    let xs ← (List.range (← IO.rand 0 50)).mapM fun _ => drawInt
    let x ← drawInt
    let y ← if i % 4 == 0 then pure x else drawInt
    unless checkSet DuplicateSet.ops xs x y && checkSet DistinctSet.ops xs x y &&
        checkSet OrderedSet.ops xs x y do
      throw <| IO.userError s!"Case {i} failed for x = {x}, y = {y}, xs = {xs}"
  IO.println s!"{raw}  {unique}  {ordered}"
  IO.println "Passed 100 cases for all three set implementations (seed 17)."
