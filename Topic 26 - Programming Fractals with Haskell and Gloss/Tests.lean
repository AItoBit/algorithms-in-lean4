import Fractals

open Topic26

#guard trunk.count == 1
#guard trunkWithBranches.count == 6
#guard iteratedTree.count == 31
#guard (tree 6).count == 19531
#guard (coloredTree 6).count == 19531
#guard (koch 6).count == 4096
#guard (snowflake 6).count == 12288
#guard (sierpinski 6).count == 729
#guard (dragon 6).count == 64
#guard green.css == "rgb(0,255,0)"
#guard brown.css == "rgb(139,100,35)"
#guard (greener brown).green > brown.green
#guard (greener brown).red < brown.red
#guard (drawings 1).map (fun d => d.picture.count) == [6, 6, 4, 12, 3, 2]

/-- Independently expand the copies, instead of multiplying by their number. -/
private def expandCount : Picture → Nat
  | .leaf _ => 1
  | .layer shapes copies child =>
    copies.foldl (fun acc _ => acc + expandCount child) shapes.length

private def check (n : Nat) (c : Color) : Bool :=
  let t := grow greener n c
  let p := grow greener (n+1) c
  let ds := drawings n
  let ok := ds.all fun d => expandCount d.picture == d.picture.count
  ok && ds.length == 6 && t.count == (tree n).count &&
    p.count == 1 + 5 * (grow greener n (greener c)).count &&
    (snowflake n).count == 3 * (koch n).count &&
    (koch n).count == (dragon n).count ^ 2 &&
    (sierpinski n).count == 3 ^ n

private def drawChannel : IO Float := do return Float.ofNat (← IO.rand 0 255)

def main (args : List String) : IO Unit := do
  IO.setRandSeed 26
  for i in [:100] do
    let n ← IO.rand 0 6
    let c := Color.mk (← drawChannel) (← drawChannel) (← drawChannel)
    unless check n c do
      throw <| IO.userError s!"Case {i} failed at step {n}, color {c.css}"
  IO.println "Passed 100 fractal cases (seed 26)."
  if args.contains "--gallery" then
    IO.FS.writeFile "gallery.html" gallery
    IO.println "Wrote gallery.html"
