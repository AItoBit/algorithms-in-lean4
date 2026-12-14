import Complexity

open Topic28

#guard sum 0 == 0 && sum 5 == 15
#guard sumFormula 5 == 15
#guard sumOfSums 5 == 35 && nestedCost 5 == 15
#guard heron 9 5 == 3.0
#guard heron 16 5 > 4.0 && heron 16 5 < 4.000001
#guard heron 16 10 == 4.0
#guard heronCost 0 == 1 && heronCost 20 == 1048576
#guard power (-3) 5 == -243 && power (-2) 6 == 64 && power 0 0 == 1
#guard powerCost 0 == 0 && powerCost 1 == 1 && powerCost 15 == 4 && powerCost 16 == 5
#guard reverseSlow [3,2,5,7] == [7,5,2,3]
#guard reverseFast [3,2,5,7] == [7,5,2,3]
#guard slowCost 4 == 11 && fastCost 4 == 5
#guard Master.depth 3 26 == 2 && Master.depth 3 27 == 3
#guard Master.depth 10 10000 == 4
#guard exponential 2 100 == 1267650600228229401496703205376

/-- All six basic algorithms and both master theorem estimates on small inputs. -/
private def check (n c k : Nat) (a : Int) (xs : List Nat) : Bool :=
  let d := Master.depth c (n+1)
  let r := n % 8
  let x := Float32.ofNat n
  sum n == sumFormula n && sumCost n == n &&
  6 * sumOfSums n == n * (n+1) * (n+2) &&
  nestedCost n == sumFormula n && nestedCost n ≤ n*n &&
  heron x r == heronShared x r && heronCost r == 2^r &&
  power a n == a^n && powerCost (n+1) == 1 + (n+1).log2 &&
  reverseSlow xs == xs.reverse && reverseFast xs == xs.reverse &&
  slowCost n == sumFormula n + 1 && fastCost n == n+1 &&
  Master.reserve c (n+c) k + (n+c)^k ≤ 2 * Master.reserve c n k &&
  c^d ≤ n+1 && n+1 < c^(d+1) && Master.depth c (c^k) == k

def main : IO Unit := do
  IO.setRandSeed 28
  for i in [:100] do
    let n ← IO.rand 0 100
    let c ← IO.rand 2 10
    let k ← IO.rand 0 8
    let a := Int.ofNat (← IO.rand 0 12) - 6
    let xs ← (List.range n).mapM (fun _ => IO.rand 0 100)
    unless check n c k a xs do
      throw <| IO.userError s!"Case {i} failed for n={n}, c={c}, k={k}, a={a}"
  IO.println "Passed 100 cases for algorithm values, cost counts and recurrence estimates (seed 28)."
