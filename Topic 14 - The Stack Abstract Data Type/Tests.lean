import Stacks

open Topic14

/- The examples from §3, including the empty cases. -/
private def sample : Stack Nat := Stack.push 1 (.push 2 (.push 3 .empty))

#guard toString (Stack.empty : Stack Nat) == "-"
#guard toString sample == "1|2|3|-"
#guard toString (Stack.push 4 sample) == "4|1|2|3|-"
#guard sample.top? == some 1
#guard sample.pop?.map toString == some "2|3|-"
#guard !sample.isEmpty && (Stack.empty : Stack Nat).isEmpty
#guard toString (ListStack.empty : ListStack Nat) == "-"
#guard toString (ListStack.push 4 sample.toListStack) == "4|1|2|3|-"
#guard sample.toListStack.pop?.map toString == some "2|3|-"
#guard (Stack.empty : Stack Empty).top?.isNone
#guard (ListStack.empty : ListStack Empty).pop?.isNone

/-- All four properties, with the original generator's right fold. -/
private def checkStack {S : Type} [DecidableEq S] (ops : StackOps Int S)
    (x : Int) (xs : List Int) : Bool :=
  let s := ops.ofList xs
  let t := ops.push x s
  decide (ops.top? t = some x) && decide (ops.pop? t = some s) &&
    ops.isEmpty ops.empty && !ops.isEmpty t &&
    (ops.top? ops.empty).isNone && (ops.pop? ops.empty).isNone

private def drawInt : IO Int := do
  return Int.ofNat (← IO.rand 0 200) - 100

def main : IO Unit := do
  IO.setRandSeed 14
  for i in [:100] do
    let xs ← (List.range (← IO.rand 0 50)).mapM fun _ => drawInt
    let x ← drawInt
    let s := Stack.ops.ofList xs
    let t := ListStack.ops.ofList xs
    unless checkStack Stack.ops x xs && checkStack ListStack.ops x xs &&
        decide (s.toListStack = t) && decide (t.items = xs) &&
        toString s == toString t do
      throw <| IO.userError s!"Case {i} failed for x = {x}, xs = {xs}"
  IO.println s!"{sample}  ->  {(sample.pop?.map toString).getD "empty"}"
  IO.println "Passed 100 cases for both stack implementations (seed 14)."
