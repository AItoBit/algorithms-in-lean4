import Queues

open Topic15

private def sample := TwoListQueue.ops.ofList [1,2,3,4,5,6,7,8,9,10]
private def raw := TwoListQueue.mk (α := Nat)

#guard toString sample == "C [10,9,8,7,6,5,4,3,2,1]"
#guard toString (TwoListQueue.enqueue 12 sample) == "C [10,9,8,7,6,5,4,3,2,1,12]"
#guard sample.front? == some 10
#guard sample.dequeue?.map toString == some "C [9,8,7,6,5,4,3,2,1]"
#guard (raw [2] [5]).valid && (raw [2] []).valid && !(raw [] [5]).valid
#guard (raw [] [2,5,3]).normalize = raw [3,5,2] []
#guard (raw [4] [2,5,3]).normalize = raw [4] [2,5,3]
#guard (raw [3,2] [5,4,7]).contents == [3,2,7,4,5]
#guard (raw [3,2] [5,4,7]).equal (raw [3] [5,4,7,2])
#guard !(raw [3,2] [5,4,7]).equal (raw [] [5,4,7,2,3])
#guard !(raw [] [1]).equal (raw [] [1])

/-- Compare both implementations to the expected sequence after every removal.
In particular, this exercises the transition from a singleton front to a rotated rear. -/
private def drain : List Int → ListQueue Int → TwoListQueue Int → Bool
  | [], p, q =>
    p.valid && q.valid && p.isEmpty && q.isEmpty &&
    p.front?.isNone && q.front?.isNone && p.dequeue?.isNone && q.dequeue?.isNone
  | x :: xs, p, q =>
    p.valid && q.valid && !p.isEmpty && !q.isEmpty &&
    p.front? == some x && q.front? == some x &&
    match p.dequeue?, q.dequeue? with
    | some p', some q' => drain xs p' q'
    | _, _ => false

private def checkQueue {Q : Type} (ops : QueueOps Int Q) (eqQ : Q → Q → Bool)
    (xs : List Int) (x y : Int) : Bool :=
  let q := ops.ofList xs
  let singleton := ops.enqueue x ops.empty
  let p := ops.enqueue y q
  let t := ops.enqueue x p
  ops.valid ops.empty && ops.isEmpty ops.empty && ops.valid q && ops.valid p &&
    ops.valid t && !ops.isEmpty p && !ops.isEmpty t &&
    ops.front? singleton == some x && ops.front? t == ops.front? p &&
    match ops.dequeue? singleton, ops.dequeue? p, ops.dequeue? t with
    | some e, some r, some s =>
      eqQ e ops.empty && ops.valid r && ops.valid s && eqQ s (ops.enqueue x r)
    | _, _, _ => false

private def drawInt : IO Int := do
  return Int.ofNat (← IO.rand 0 200) - 100

/-- §3.2 gives the empty queue weight 1 and lengths 10–100 total weight 30. -/
private def drawInputs : IO (List Int) := do
  if (← IO.rand 0 30) == 0 then return []
  (List.range (← IO.rand 10 100)).mapM fun _ => drawInt

def main : IO Unit := do
  IO.setRandSeed 15
  for i in [:100] do
    let xs ← drawInputs
    let x ← drawInt
    let y ← drawInt
    let p := ListQueue.ops.ofList xs
    let q := TwoListQueue.ops.ofList xs
    unless checkQueue ListQueue.ops (fun a b => decide (a = b)) xs x y &&
        checkQueue TwoListQueue.ops TwoListQueue.equal xs x y &&
        drain xs.reverse p q &&
        drain (xs.reverse ++ [x]) (ListQueue.enqueue x p) (TwoListQueue.enqueue x q) do
      throw <| IO.userError s!"Case {i} failed for xs = {xs}, x = {x}, y = {y}"
  IO.println (toString sample)
  IO.println "Passed 100 cases for both queue implementations (seed 15)."
