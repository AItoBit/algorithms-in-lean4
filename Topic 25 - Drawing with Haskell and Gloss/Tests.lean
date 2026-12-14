import Drawing

open Topic25 Topic25.Picture

#guard closePath [] == []
#guard rectanglePath 200 100 == [(-100,-50),(-100,50),(100,50),(100,-50)]
#guard rectangleUpperPath 200 100 == [(-100,0),(-100,100),(100,100),(100,0)]
#guard steps (-100) 40 6 == [-100,-60,-20,20,60,100]
#guard parabolaPath.head? == some (-200,400)
#guard parabolaPath[20]? == some (0,0)
#guard parabolaPath.getLast? == some (200,400)
#guard Svg.rgb brown == "rgb(204,77,0)"
#guard Svg.rgb ⟨2,-1,0.5,1⟩ == "rgb(255,0,128)"
#guard Svg.escape "a < b & 'c' > \"d\"" == "a &lt; b &amp; &apos;c&apos; &gt; &quot;d&quot;"
#guard Svg.escape "A\x00B" == "A�B"
#guard Svg.render redOnGreen == Svg.render greenSquare ++ Svg.render redSquare
#guard Svg.render greenOnRed != Svg.render redOnGreen
#guard (Svg.render (rotate 15 (circle 5))).startsWith "<g transform=\"rotate(-15)\">"
#guard (Svg.render (arc 0 90 100)).startsWith "<path d=\"M100,0 A100,100 0 0 1 0,100\""
#guard Svg.render (arc 0 360 10) == Svg.render (circle 10)
#guard Svg.render (thickArc 0 90 10 0) == Svg.render (arc 0 90 10)
#guard Svg.render (thickCircle 100 0) == Svg.render (circle 100)
#guard (Svg.render (text "</text><script>")).endsWith "&lt;/text&gt;&lt;script&gt;</text>"
#guard Gallery.allExamples.length == 30
#guard ((Svg.render star).splitOn "<circle ").length == 37
#guard ((Svg.render squareGrid).splitOn "<circle ").length == 26
#guard ((Svg.render expanding).splitOn "<circle ").length == 37

private def checkCase (n m : Nat) (x y : Float) : Bool :=
  let xs := steps x 2 n
  let ys := steps y 3 m
  let shapes := grid xs ys fun a b => translate a b (circle 3)
  let a := (xs.map circle)
  let b := (ys.map fun d => rotate d (rectangleWire 12 16))
  let ps := plotPath (fun z => z*z) xs
  let label := s!"<point x=\"{x}\">&{y}</point>"
  let svg := Svg.display label 500 300 .white (pictures [pictures shapes, text label])
  (closePath ps).getLast? == ps.head? &&
    (ps.map Prod.fst == xs) && (ps.map Prod.snd == xs.map fun z => z*z) &&
    (shapes.length == n * m) &&
    (Svg.render (pictures (a ++ b)) == Svg.render (pictures [pictures a, pictures b])) &&
    !(Svg.escape label).contains '<' &&
    (svg.splitOn "<circle ").length == n*m+1 &&
    svg.startsWith "<svg " && svg.endsWith "</svg>"

def main (args : List String) : IO Unit := do
  IO.setRandSeed 25
  for i in [:100] do
    let n ← IO.rand 0 12
    let m ← IO.rand 0 12
    let x := Float.ofNat (← IO.rand 0 200) - 100
    let y := Float.ofNat (← IO.rand 0 200) - 100
    unless checkCase n m x y do
      throw <| IO.userError s!"Case {i} failed for n = {n}, m = {m}, x = {x}, y = {y}"
  IO.println "Passed 100 drawing cases (seed 25)."
  if args.contains "--gallery" then
    Gallery.write
    IO.println "Wrote 30 drawings to gallery.html."
