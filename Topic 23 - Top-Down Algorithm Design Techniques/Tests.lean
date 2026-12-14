import TopDown

open Topic23

section SortExamples
open Sorting
#guard merge [1,3] [2,4,6] == [1,2,3,4,6]
#guard mergeSort [3,1,4,1,5,9,2,8] == [1,1,2,3,4,5,8,9]
#guard quickSort [3,1,4,1,5,9,2,8] == [1,1,2,3,4,5,8,9]
#guard quickSort ([] : List Nat) == []
#guard mergeSort [1] == [1]
#guard quickSort [4,4,4] == [4,4,4]
end SortExamples

section SearchExamples
private def expand (n : Nat) : List Nat := [2*n+1, 2*n+2]
private def finish (n : Nat) : Bool := decide (n ≥ 3)
private def before (a b : Nat) : Bool := a < b

#guard Search.dfs expand finish 2 0 == [3,4,5,6]
#guard Search.dfs expand finish 1 0 == []
#guard (Search.bestFirst before expand finish 7 0).solutions == [3,4,5,6]
#guard (Search.bestFirst before expand finish 3 0).pending == [3,4,5,6]
#guard (Search.hillClimb before expand finish 3 0).solutions == [3]
#guard (Search.hillClimb before expand finish 0 0).pending == [0]
end SearchExamples

#guard !Queens.valid [(1,1)] (2,2)
#guard Queens.valid [(1,1)] (2,3)
#guard (Queens.next ⟨1,4,[]⟩).map Queens.Node.board == [[(1,1)],[(1,2)],[(1,3)],[(1,4)]]
#guard Queens.count 0 == 1
#guard (Queens.first? 3).isNone
#guard Queens.count 4 == 2

section PackExamples
open Knapsack
#guard solve? [(2,3),(3,5),(4,6),(5,10)] 8 == some ([(5,10),(3,5)],15)
#guard solve? [(2,3),(3,5),(5,6)] 10 == some ([(3,5),(3,5),(2,3),(2,3)],16)
#guard solve? [(2,2.8),(3,4.4),(5,6.1)] 10 == some ([(3,4.4),(3,4.4),(2,2.8),(2,2.8)],14.4)
#guard solve? [] 10 == some ([],0)
#guard solve? [(2,3)] 1 == some ([],0)
#guard (solve? [(0,3)] 2).isNone
#guard (solve? [(2,-1)] 4).isNone
#guard solve? [(1,1),(2,2)] 2 == some ([(2,2)],2)
#guard solve? [(2,2),(1,1)] 2 == some ([(2,2)],2)
#guard (start [(2,5),(2,3),(1,4)] 6).available == [(1,4),(2,3),(2,5)]
end PackExamples

#guard Puzzle.distance (2,7) (4,1) == 8
#guard Puzzle.adjacent (3,2) (3,1)
#guard !Puzzle.adjacent (3,2) (1,2)
#guard Puzzle.heuristic Puzzle.initial == 12
#guard Puzzle.heuristic Puzzle.target == 0
#guard (Puzzle.moves Puzzle.initial).length == 4
#guard (Puzzle.solve 1).pending.length == 4

#guard Coins.next (199,[]) == [(198,[1]),(197,[2]),(194,[5]),(189,[10]),
  (179,[20]),(149,[50]),(99,[100])]
#guard Coins.change? 0 == some []
#guard Coins.change? 199 == some [2,2,5,20,20,50,100]
#guard (Prim.next Prim.exampleGraph ⟨0,[1],[2,3,4,5],[]⟩).map Prim.Node.cost == [12,34,78]
#guard Prim.tree? Prim.exampleGraph == some [(2,4,55),(1,3,34),(2,5,32),(1,2,12)]
#guard (Prim.tree? ⟨[1,2],[]⟩).isNone
#guard Prim.tree? ⟨[1],[]⟩ == some []
#guard Prim.tree? ⟨[1,2,3],[(1,2,1),(1,3,1)]⟩ == some [(1,3,1),(1,2,1)]
#guard Prim.tree? ⟨[1,2],[(1,2,7),(1,2,1)]⟩ == some [(1,2,7)]

def main : IO Unit := do
  let boards := Queens.solutions 8
  unless boards.length == 92 &&
      boards.head? == some [(1,1),(2,5),(3,8),(4,6),(5,3),(6,7),(7,2),(8,4)] do
    throw (IO.userError "Unexpected 8-queens solutions")
  let report := Puzzle.solve 1135
  let some path := report.solutions.head?
    | throw (IO.userError "No puzzle solution within 1135 expansions")
  unless path.current == Puzzle.target && path.prior.length == 20 do
    throw (IO.userError "Unexpected puzzle solution")
  IO.println s!"8 queens: {boards.length} solutions. 8-puzzle: {path.prior.length} slides."
  IO.setRandSeed 23
  for i in [:100] do
    let xs ← (List.range (← IO.rand 0 40)).mapM fun _ => do
      return Int.ofNat (← IO.rand 0 20) - 10
    let sorted := xs.mergeSort
    unless Sorting.mergeSort xs == sorted && Sorting.quickSort xs == sorted do
      throw (IO.userError s!"Failed sorting case {i}: {xs}")
    let n ← IO.rand 0 1000
    let some coins := Coins.change? n
      | throw (IO.userError s!"No change returned for {n}")
    unless coins.sum == n && coins.all Coins.denominations.contains do
      throw (IO.userError s!"Invalid change for {n}: {coins}")
  IO.println "Passed 100 cases for both sorts and coin change (seed 23)."
