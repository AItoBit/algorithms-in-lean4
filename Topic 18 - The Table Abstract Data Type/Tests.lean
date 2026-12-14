import Tables

open Topic18 Topic18.Examples

/-! ## Inclusive indexing, including rectangular products -/

#guard Ix.range (0, 4) == [0,1,2,3,4]
#guard Ix.range (3, 9) == [3,4,5,6,7,8,9]
#guard Ix.range ((-2 : Int), 2) == [-2,-1,0,1,2]
#guard Ix.range (4, 3) == []
#guard Ix.range ('b', 'f') == "bcdef".toList
#guard Ix.range (false, true) == [false, true]
#guard Ix.range (Ordering.lt, Ordering.gt) == [.lt, .eq, .gt]
#guard Ix.range ((0,0), (1,2)) == [(0,0),(0,1),(0,2),(1,0),(1,1),(1,2)]
#guard Ix.index? (3, 9) 5 == some 2
#guard Ix.index? ('b', 'f') 'e' == some 3
#guard Ix.index? ((0,0), (1,2)) (1,1) == some 4
#guard Ix.index? (3, 9) 10 == none
#guard Ix.inRange (0, 4) 3 && !Ix.inRange (0, 4) 7
#guard Ix.inRange ((0,0),(1,2)) (1,1) && !Ix.inRange ((0,0),(1,2)) (1,5)
#guard Ix.rangeSize (3,9) == 7
#guard Ix.rangeSize ('b','f') == 5
#guard Ix.rangeSize ((0,0),(1,2)) == 6

/-! ## Immutable arrays, batch updates, accumulation and recursion -/

#guard (BoundedArray.array? (1,3) [(3,6),(1,2),(2,4)]).map BoundedArray.elems ==
  some ([2,4,6].map some)
#guard (squares 5).elems == [0,1,4,9,16,25].map some
#guard letters.map BoundedArray.elems == some ("face".toList.map some)
#guard (letters.bind (fun t => t.lookup 3)) == some 'c'
#guard matrix.lookup (2,3) == some 6
#guard matrix.bounds == ((1,1),(2,3))
#guard matrix.indices == [(1,1),(1,2),(1,3),(2,1),(2,2),(2,3)]
#guard matrix.elems == [1,2,3,2,4,6].map some
#guard matrix.assocs == matrix.indices.zip ([1,2,3,2,4,6].map some)
#guard (matrix.update? [((1,1),4), ((2,2),8)]).map BoundedArray.elems ==
  some ([4,2,3,2,8,6].map some)
#guard matrix.lookup (1,1) == some 1
#guard (matrix.update? [((3,1),7)]).isNone
#guard (BoundedArray.array? (1,4) [(1,1),(2,4),(3,9),(4,16),(5,25)]).isNone
#guard (BoundedArray.array? (1,4) [(1,1),(2,4),(3,9)]).map BoundedArray.elems ==
  some [some 1, some 4, some 9, none]
#guard (fibs 0).elems == [some 1]
#guard (fibs 7).elems == [1,1,2,3,5,8,13,21].map some
#guard (BoundedArray.listArray (2,5) "Roma".toList).elems == "Roma".toList.map some
#guard (BoundedArray.listArray ((1,2),(2,4)) (List.range' 5 8)).elems ==
  [5,6,7,8,9,10].map some
#guard (BoundedArray.accumArray? (· + ·) 0 (1,3) [(1,4),(2,5),(1,2)]).map
  BoundedArray.elems == some ([6,5,0].map some)
#guard (BoundedArray.accumArray? (· * ·) 1 (1,3) [(1,4),(2,5),(1,2)]).map
  BoundedArray.elems == some ([8,5,1].map some)
#guard (BoundedArray.histogram (0,5) [3,1,4,1,5,4,2,7]).elems ==
  [0,2,1,1,2,1].map some

/-! ## Examples and boundary conditions for the three representations -/

private def t1 : List (Int × Int) :=
  (Ix.range ((1 : Int),6)).map fun i => (i, if i < 3 then i else 3-i)

private def t2 : List (Nat × Nat) := [(4,89),(1,90),(2,67)]

#guard (BoundedArray.histogramViaAccum? (0,5) [3,1,4,1,5,4,2,7]).map BoundedArray.elems ==
  some ([0,2,1,1,2,1].map some)
#guard toString (FunctionTable.fromList t1) == "<<A table>>"
#guard FunctionTable.fromList t1 6 == some (-3)
#guard FunctionTable.put (FunctionTable.fromList t1) 6 9 6 == some 9
#guard FunctionTable.fromList t2 2 == some 67
#guard FunctionTable.fromList t2 5 == none
#guard AssocTable.find 6 t1 == some (-3)
#guard AssocTable.find 6 (AssocTable.update 6 9 t1) == some 9
#guard AssocTable.samePairs t1 [(1,1),(3,0),(2,2),(4,-1),(5,-2),(6,-3)]
#guard (BoundedArray.fromList? t1).bind (fun a => a.lookup 6) == some (-3)
#guard (BoundedArray.fromList? t1).bind (fun a => (a.put 6 9).lookup 6) == some 9
#guard (BoundedArray.fromList? [(1,5),(3,7),(2,4)]).map BoundedArray.elems ==
  some ([5,4,7].map some)
#guard (BoundedArray.fromList? ([] : List (Nat × Nat))).isNone

-- The keys 1, 2 and 4 span [1,4]. Index 3 exists but has no initial value.
#guard (BoundedArray.fromList? t2).map BoundedArray.bounds == some (1,4)
#guard (BoundedArray.fromList? t2).map (fun a => a.hasIndex 3 && a.hasIndex 4) == some true
#guard (BoundedArray.fromList? t2).bind (fun a => a.lookup 3) == none
#guard (BoundedArray.fromList? t2).bind (fun a => (a.put 3 8).lookup 3) == some 8
#guard (BoundedArray.fromList? t2).bind (fun a => (a.put 5 8).lookup 5) == none
#guard FunctionTable.fromList [(1,2),(1,3)] 1 == some 2
#guard AssocTable.update 1 4 [(1,2),(1,3)] == [(1,4),(1,3)]
#guard (BoundedArray.array? (1,1) [(1,2),(1,3)]).bind (fun a => a.lookup 1) == some 3
#guard !AssocTable.samePairs [(1,2),(1,2)] [(1,2),(1,2)]

/-! ## The four property tests, with a reproducible nonempty generator -/

private def checkLaws {T : Type} (o : TableOps Nat Int T) (t : T)
    (i j : Nat) (v w : Int) (keys : List Nat) : Bool :=
  let p := o.put t i v
  let q := o.put t j w
  let same := fun a b => keys.all fun k => o.lookup a k == o.lookup b k
  same (o.put p i w) (o.put t i w) &&
    same (o.put p j w) (o.put q i v) &&
    o.lookup p i == (if o.writable t i then some v else o.lookup t i) &&
    o.lookup (o.put q i v) j == o.lookup q j

private def drawInt : IO Int := do
  return Int.ofNat (← IO.rand 0 200) - 100

def main : IO Unit := do
  IO.setRandSeed 18
  for c in [:100] do
    let x ← drawInt
    let xs ← (List.range (← IO.rand 0 20)).mapM fun _ => drawInt
    let a := AssocTable.generated x xs
    let f := FunctionTable.fromList a.pairs
    let some b := BoundedArray.fromList? a.pairs
      | throw (IO.userError s!"Invalid generated table in case {c}")
    let n := xs.length + 1
    let i ← IO.rand 0 (n+1)
    let j := (i + (← IO.rand 1 (n+1))) % (n+2)
    let v ← drawInt
    let w ← drawInt
    let keys := List.range (n+2)
    unless i != j &&
        checkLaws FunctionTable.ops f i j v w keys &&
        checkLaws AssocTable.ops a i j v w keys &&
        checkLaws BoundedArray.ops b i j v w keys &&
        (keys.all fun k => f k == a.lookup k && f k == b.lookup k) &&
        AssocTable.samePairs ((a.put i v).put j w).pairs ((a.put j w).put i v).pairs &&
        AssocTable.samePairs ((a.put i v).put i w).pairs (a.put i w).pairs do
      throw (IO.userError s!"Case {c} failed for {a.pairs}, i={i}, j={j}, v={v}, w={w}")
  IO.println "Passed 100 cases for all three table implementations (seed 18)."
