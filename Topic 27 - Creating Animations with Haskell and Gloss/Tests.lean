import Animations

open Topic27

private def drawable : Picture Float → Bool
  | .blank => true
  | .reuse => false
  | .box w h _ _ => w.isFinite && h.isFinite && w > 0 && h > 0
  | .circle r _ _ => r.isFinite && r >= 0
  | .line x y _ => x.isFinite && y.isFinite
  | .label t => t.isFinite
  | .over p q => drawable p && drawable q
  | .move x y p => x.isFinite && y.isFinite && drawable p
  | .turn d p => d.isFinite && drawable p
  | .scale k p => k.isFinite && k > 0 && drawable p

private def close (x y : Float) : Bool := (x-y).abs < 0.000001

private def motionsMatch (t : Float) : Bool :=
  match rotatingSquare.frame t, slidingCircle.frame t, changingRadius.frame t,
      orbit.frame t, clock.frame t with
  | .turn a (.box w h .black .clear),
    .move x y (.circle r .red .clear),
    .circle radius .clear .black,
    .turn angle (.move d z (.circle point .black .clear)),
    .over (.circle face .gray .clear)
      (.over (.turn m (.line _ u .black)) (.turn s (.line _ v .black))) =>
    close a (t * 60) && w == 100 && h == 100 &&
    close x (50 * t - 900) && y == 0 && r == 25 &&
    close radius ((t / 4).sin.abs * 800) &&
    close angle (t * 60) && d == 400 && z == 0 && point == 10 &&
    face == 250 && close m (t / 10) && close s (6*t) && u == 250 && v == 250
  | _, _, _, _, _ => false

#guard scenes.length == 7
#guard rotatingSquare.width == 500 && rotatingSquare.height == 500
#guard scenes.tail.all (fun s => s.width == 1800 && s.height == 820)
#guard motionsMatch 0
#guard motionsMatch 18
#guard motionsMatch 36
#guard (tree.frame 0).count .boxes == 130
#guard (clockFractal.frame 0).count .circles == 363
#guard (clockFractal.frame 0).count .lines == 363
#guard (clockFractal.frame 0).count .labels == 39
#guard (Picture.expand (treeLayers 0)).count .boxes == 0
#guard (Picture.expand (clockLayers 0)).count .circles == 0
#guard (Picture.expand (clockLayers 2)).count .labels == 0

def main (args : List String) : IO Unit := do
  IO.setRandSeed 27
  for i in [:100] do
    let t := (← IO.rand 0 3600000).toFloat / 1000
    unless motionsMatch t && scenes.all (fun s => drawable (s.frame t)) &&
        (tree.frame t).count .boxes == 130 && (clockFractal.frame t).count .circles == 363 do
      throw <| IO.userError s!"Case {i} failed at time {t}"
  IO.println "Passed 100 sampled times across seven animations (seed 27)."
  if args.contains "--gallery" then
    IO.FS.writeFile "gallery.html" Browser.galleryHtml
    IO.println "Wrote gallery.html"
