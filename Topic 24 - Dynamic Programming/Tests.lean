import DynamicProgramming

open Topic24

#guard fib 8 == 21
#guard fib 30 == 832040
#guard fibs 10 == [0,1,1,2,3,5,8,13,21,34]
#guard dynamic fibStep 7 == #[0,1,1,2,3,5,8]

private def dims := #[30,1,40,10,25]
private def costs := [30*1*40 + 30*40*10 + 30*10*25,
  40*10*25 + 1*40*25 + 30*1*25, 30*1*40 + 40*10*25 + 30*40*25,
  1*40*10 + 1*10*25 + 30*1*25, 1*40*10 + 30*1*10 + 30*10*25]

#guard costs == [20700,11750,41200,1400,8200]
#guard (matrixChain? dims).map Plan.cost == costs.min?
#guard (matrixChainDC? dims).map Plan.cost == some 1400
#guard (matrixChain? dims).map (fun p => toString p.chain) == some "(A1*((A2*A3)*A4))"
#guard (direct dims 2 2).cost == 650
#guard matrixEntries dims == [((1,1),(0,1)),((1,2),(1200,1)),((1,3),(700,1)),
  ((1,4),(1400,1)),((2,2),(0,2)),((2,3),(400,2)),((2,4),(650,3)),
  ((3,3),(0,3)),((3,4),(10000,3)),((4,4),(0,4))]
#guard (matrixChain? (List.range' 1 20).toArray).map Plan.cost == some 2658
#guard (matrixChain? #[10]).isNone
#guard (matrixChain? #[10,5]).map Plan.cost == some 0
#guard (matrixChain? #[5,10,3,12,5,50,6]).map Plan.cost == some 2010

private def complete (xs : Array (Array Nat)) : Weights := xs.map (·.map some)

private def graph := complete #[
  #[0,4,1,6,100,100], #[4,0,1,100,5,100], #[1,1,0,100,8,2],
  #[6,100,100,0,100,2], #[100,5,8,100,0,5], #[100,100,2,2,5,0]]

private def directed := complete #[
  #[0,4,100,100,100,2], #[1,0,3,4,100,100], #[6,3,0,7,100,100],
  #[6,100,100,0,2,100], #[100,100,100,5,0,100], #[100,100,100,2,3,0]]

private def expected : List Route := [
  ⟨2,[1,3,2]⟩, ⟨1,[1,3]⟩, ⟨5,[1,3,6,4]⟩, ⟨7,[1,3,2,5]⟩, ⟨3,[1,3,6]⟩,
  ⟨1,[2,3]⟩, ⟨5,[2,3,6,4]⟩, ⟨5,[2,5]⟩, ⟨3,[2,3,6]⟩, ⟨4,[3,6,4]⟩,
  ⟨6,[3,2,5]⟩, ⟨2,[3,6]⟩, ⟨7,[4,6,5]⟩, ⟨2,[4,6]⟩, ⟨5,[5,6]⟩]

#guard (upperTriangle graph).map Prod.snd == expected.map some
#guard atRoute (floyd directed) 1 5 == some ⟨5,[1,6,5]⟩
#guard atRoute (floyd directed) 2 1 == some ⟨1,[2,1]⟩
#guard Mask.members 24 == [3,4]
#guard Mask.members 30 == [1,2,3,4]
#guard Mask.members 22 == [1,2,4]
#guard Mask.members (Mask.full 5) == [1,2,3,4,5]
#guard salesman graph == some ⟨20,[6,4,1,3,2,5,6]⟩
#guard salesman #[] == none
#guard salesman #[#[some 0]] == some ⟨0,[1,1]⟩
private def disconnected : Weights := #[#[some 0,none],#[none,some 0]]
#guard salesman disconnected == none
#guard atRoute (floyd disconnected) 1 2 == none

/-- An independent small-instance oracle enumerates every visit order. -/
private def orders : List Nat → List (List Nat)
  | [] => [[]]
  | x :: xs => (orders xs).flatMap fun ys =>
    (List.range (ys.length+1)).map fun i => ys.take i ++ x :: ys.drop i

private def pathCost (g : Weights) (i : Nat) : List Nat → Option Nat
  | [] => some 0
  | j :: js => do return (← weight g i j) + (← pathCost g j js)

private def brute (g : Weights) : Option Nat :=
  let n := g.size
  ((orders (List.range' 1 (n-1))).filterMap fun xs => pathCost g n (xs ++ [n])).min?

private def checkRoutes (g : Weights) : Bool :=
  let paths := floyd g
  let ns := List.range' 1 g.size
  ns.all fun i => ns.all fun j =>
    match atRoute paths i j with
    | none => false
    | some r =>
      (r.vertices.head? == some i) && (r.vertices.getLast? == some j) &&
      (pathCost g i (r.vertices.drop 1) == some r.cost) &&
      ns.all fun k =>
        match via paths i j k with
        | none => false
        | some a => decide (r.cost ≤ a.cost)

def main : IO Unit := do
  IO.setRandSeed 24
  for c in [:100] do
    let n ← IO.rand 2 6
    let ds := (← (List.range (n+1)).mapM fun _ => IO.rand 1 30).toArray
    let g := complete (← (List.range n).mapM fun _ => do
      return (← (List.range n).mapM fun _ => IO.rand 1 30).toArray).toArray
    let some r := salesman g | throw <| IO.userError s!"No tour for case {c}"
    unless decide (matrixChain? ds = matrixChainDC? ds) &&
        fib (c%16) == fibR (c%16) && checkRoutes g && brute g == some r.cost &&
        r.vertices.head? == some n && r.vertices.getLast? == some n &&
        (r.vertices.drop 1).mergeSort == List.range' 1 n &&
        pathCost g n (r.vertices.drop 1) == some r.cost do
      throw <| IO.userError s!"Case {c} failed for dimensions {ds} and weights {g}"
  IO.println s!"Matrix chain cost {(matrixChain? dims).map Plan.cost}, tour {repr (salesman graph)}"
  IO.println "Passed 100 cases for all four algorithms (seed 24)."
