import Std

/-!
# Topic 25 · Drawing with algebraic data types

A Lean adaptation of José A. Alonso Jiménez's Gloss examples.
https://jaalonso.github.io/materias/PFconHaskell/temas/tema-25.html

Pictures are data. The renderer below translates them to inline SVG without
an external graphics library. The origin is at the center, positive y points
upwards, rotations are clockwise, and arcs run counterclockwise.
-/

set_option autoImplicit false

namespace Topic25

/-! ## 3–6. Paths, transformations, color and layering -/

abbrev Point := Float × Float
abbrev Path := List Point

structure Color where
  r : Float
  g : Float
  b : Float
  a : Float := 1
  deriving Repr

namespace Color

def clamp (v : Float) : Float :=
  if v.isFinite then min 1 (max 0 v) else 0

def greyN (v : Float) : Color := ⟨v, v, v, 1⟩
def black := greyN 0
def white := greyN 1
def red : Color := ⟨1, 0, 0, 1⟩
def green : Color := ⟨0, 1, 0, 1⟩
def blue : Color := ⟨0, 0, 1, 1⟩
def yellow : Color := ⟨1, 1, 0, 1⟩
def cyan : Color := ⟨0, 1, 1, 1⟩
def magenta : Color := ⟨1, 0, 1, 1⟩
def rose : Color := ⟨1, 0, 0.5, 1⟩
def violet : Color := ⟨0.5, 0, 1, 1⟩
def azure : Color := ⟨0, 0.5, 1, 1⟩
def aquamarine : Color := ⟨0, 1, 0.5, 1⟩
def chartreuse : Color := ⟨0.5, 1, 0, 1⟩
def orange : Color := ⟨1, 0.5, 0, 1⟩

def dark (c : Color) : Color :=
  ⟨clamp (c.r - 0.2), clamp (c.g - 0.2), clamp (c.b - 0.2), c.a⟩

theorem dark_alpha (c : Color) : c.dark.a = c.a := rfl

end Color

inductive Picture where
  | line (points : Path)
  | polygon (points : Path)
  | text (label : String)
  | pictures (layers : List Picture)
  | translate (x y : Float) (child : Picture)
  | rotate (clockwiseDegrees : Float) (child : Picture)
  | scale (sx sy : Float) (child : Picture)
  | color (ink : Color) (child : Picture)
  | ring (radius thickness : Float) (solid : Bool)
  | circularArc (start stop radius thickness : Float) (solid : Bool)
  deriving Repr

open Picture

def square : Path := [(72,72), (144,72), (144,144), (72,144), (72,72)]
def secondSquare : Path := [(0,0), (100,0), (100,100), (0,100), (0,0)]
def twoSquares := pictures [line square, line secondSquare]

def composeExample (p : Picture) : Picture :=
  translate 0 200 (rotate 20 (scale 0.5 0.3 p))

def withTitle : Picture :=
  pictures [line square, rotate (-10) (translate (-70) 0 (scale 0.2 0.2 (text "Un cuadrado")))]

def redSquare := color .red (polygon square)
def greenSquare := color .green (polygon secondSquare)
def redOnGreen := pictures [greenSquare, redSquare]
def greenOnRed := pictures [redSquare, greenSquare]

/-! ## 7. Predefined shapes -/

def circle (r : Float) : Picture := ring r 0 false
def circleSolid (r : Float) : Picture := ring r 0 true
def thickCircle (r w : Float) : Picture := ring r w false
def arc (a b r : Float) : Picture := circularArc a b r 0 false
def arcSolid (a b r : Float) : Picture := circularArc a b r 0 true
def thickArc (a b r w : Float) : Picture := circularArc a b r w false

def polar (degrees radius : Float) : Point :=
  let radians := degrees * (3.141592653589793 / 180)
  (radius * radians.cos, radius * radians.sin)

def sectorWire (a b r : Float) : Picture :=
  let radius := r.abs
  pictures [arc a b radius, line [(0,0), polar a radius], line [(0,0), polar b radius]]

def closePath : Path → Path
  | [] => []
  | p :: ps => (p :: ps) ++ [p]

def lineLoop (ps : Path) : Picture := line (closePath ps)

def trianglePath : Path := [(-123,-99), (15,17), (107,-73)]

def rectanglePath (w h : Float) : Path :=
  let x := w / 2
  let y := h / 2
  [(-x,-y), (-x,y), (x,y), (x,-y)]

def rectangleUpperPath (w h : Float) : Path :=
  let x := w / 2
  [(-x,0), (-x,h), (x,h), (x,0)]

def rectangleWire (w h : Float) := lineLoop (rectanglePath w h)
def rectangleSolid (w h : Float) := polygon (rectanglePath w h)
def rectangleUpperWire (w h : Float) := lineLoop (rectangleUpperPath w h)
def rectangleUpperSolid (w h : Float) := polygon (rectangleUpperPath w h)

theorem closePath_endpoints (ps : Path) : (closePath ps).getLast? = ps.head? := by
  cases ps with
  | nil => rfl
  | cons p ps => exact List.getLast?_concat

theorem closePath_length (p : Point) (ps : Path) :
    (closePath (p :: ps)).length = (p :: ps).length + 1 := by
  simp [closePath]

theorem rectangle_sizes (w h : Float) :
    (rectanglePath w h).length = 4 ∧ (rectangleUpperPath w h).length = 4 ∧
    (closePath (rectanglePath w h)).length = 5 ∧
    (closePath (rectangleUpperPath w h)).length = 5 := ⟨rfl, rfl, rfl, rfl⟩

/-! ## 8–9. List comprehensions and sampled functions -/

/-- A counted progression keeps both endpoints of the lecture examples. -/
def steps (start step : Float) (count : Nat) : List Float :=
  (List.range count).map fun i => start + step * Float.ofNat i

def grid (xs ys : List Float) (f : Float → Float → Picture) : List Picture :=
  xs.flatMap fun x => ys.map (f x)

theorem steps_length (start step : Float) (count : Nat) :
    (steps start step count).length = count := by simp [steps]

theorem grid_length (xs ys : List Float) (f : Float → Float → Picture) :
    (grid xs ys f).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [grid]
  | cons x xs ih =>
    unfold grid at *
    simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons,
      ih, Nat.succ_mul, Nat.add_comm]

def concentric := pictures ((steps 10 10 10).map circle)
def shifted := pictures ((steps (-100) 40 6).map fun x => translate x 0 (circle 80))
def growing := pictures ((steps 10 10 10).map fun x => translate x 0 (circle x))
def rotated := pictures ((steps 0 10 10).map fun x => rotate x (rectangleWire 200 200))
def moving := pictures ((steps (-45) 10 10).map fun x =>
  translate x 0 (rotate x (rectangleWire 200 200)))
def squareGrid := pictures (grid (steps (-200) 100 5) (steps (-200) 100 5) fun x y =>
  translate x y (circle 10))

/-- The angles 0° and 360° intentionally draw the same spoke. -/
def star := pictures (grid (steps 50 50 4) (steps 0 45 9) fun x a =>
  rotate a (translate x 0 (circle 10)))
def expanding := pictures (grid (steps 10 10 4) (steps 0 45 9) fun x a =>
  rotate a (translate (5 * x) 0 (circle x)))

def plotPath (f : Float → Float) (xs : List Float) : Path := xs.map fun x => (x, f x)

theorem plot_abscissas (f : Float → Float) (xs : List Float) :
    (plotPath f xs).map Prod.fst = xs := by simp [plotPath, Function.comp_def]

theorem plot_ordinates (f : Float → Float) (xs : List Float) :
    (plotPath f xs).map Prod.snd = xs.map f := by simp [plotPath, Function.comp_def]

def parabolaPath := plotPath (fun x => x * x / 100) (steps (-200) 10 41)
def parabola := color .red (translate 0 (-200) (line parabolaPath))

theorem parabola_samples : parabolaPath.length = 41 := by
  simp only [parabolaPath, plotPath, List.length_map, steps_length]

/-! ## 10. Building scenes from smaller pictures -/

def elephant : Picture :=
  pictures [
    rotate 20 (scale 3 2 (translate 30 40 (circleSolid 25))),
    translate 150 (-20) (rectangleSolid 40 80),
    translate (-10) 40 (scale 1.5 1 (circleSolid 80)),
    translate 50 (-50) (rectangleSolid 40 70),
    translate (-60) (-50) (rectangleSolid 40 70),
    translate (-140) 50 (rotate (-100) (rectangleSolid 10 40))]

def brown := Color.orange.dark
def lightGrey := Color.white.dark
def grey := lightGrey.dark

def table := color brown (rectangleSolid 500 500)
def plate := pictures [color grey (circleSolid 175), color lightGrey (circleSolid 150)]
def carrot := color .orange (polygon [(-5,-40), (-20,40), (20,40), (5,-40)])

def broccoli := color Color.green.dark (pictures [
  translate 0 (-15) (rectangleSolid 30 50),
  translate (-15) 0 (circleSolid 25), translate 15 0 (circleSolid 25),
  translate 0 15 (circleSolid 25)])

def food := pictures [
  translate (-50) 50 (rotate 45 carrot),
  translate (-20) (-40) (rotate 20 broccoli),
  translate 60 (-30) (rotate (-10) broccoli)]

def fork := color lightGrey (pictures [
  rectangleSolid 10 250, translate 0 80 (rectangleSolid 40 10),
  translate (-15) 100 (rectangleSolid 10 45), translate 15 100 (rectangleSolid 10 45)])

def knife := color lightGrey (pictures [
  translate 0 (-25) (rectangleSolid 30 200),
  polygon [(-15,75), (-5,105), (15,125), (15,75)]])

def meal := pictures [table, plate, food, translate 200 0 fork, translate (-200) 0 knife]

/-! ## A pure SVG backend -/

namespace Svg

/-- Encode data in XML text or attributes. Replace forbidden XML characters. -/
def encodeChar (c : Char) : List Char :=
  match c with
  | '<' => "&lt;".toList
  | '>' => "&gt;".toList
  | '&' => "&amp;".toList
  | '"' => "&quot;".toList
  | '\'' => "&apos;".toList
  | c =>
    if (c.toNat < 32 && ![9,10,13].contains c.toNat) || c.toNat == 65534 || c.toNat == 65535
    then ['�'] else [c]

def escape (s : String) : String := String.mk (s.toList.flatMap encodeChar)

theorem encoded_no_open (c : Char) : '<' ∉ encodeChar c := by
  unfold encodeChar
  split <;> first | decide | split <;> simp_all
  exact Ne.symm (by assumption)

theorem escape_no_open (s : String) : '<' ∉ (escape s).toList := by
  change '<' ∉ s.toList.flatMap encodeChar
  rw [List.mem_flatMap]
  rintro ⟨c, _, h⟩
  exact encoded_no_open c h

/-- Keep SVG numbers compact. Invalid floating-point values produce zero. -/
def number (x : Float) : String :=
  if !x.isFinite || x == 0 then "0"
  else
    let s := x.toString
    let t := if s.contains '.' then s.dropRightWhile (· == '0') else s
    if t.endsWith "." then t.dropRight 1 else t

def point (p : Point) : String := number p.1 ++ "," ++ number p.2
def points (ps : Path) : String := String.intercalate " " (ps.map point)

def channel (x : Float) : Nat := ((255 * Color.clamp x).round).toUInt32.toNat

def rgb (c : Color) : String :=
  s!"rgb({channel c.r},{channel c.g},{channel c.b})"

def fill : String := "fill=\"currentColor\" stroke=\"none\""

def stroke (width : Float) : String :=
  let w := if width == 0 then "1.5" else number width.abs
  s!"fill=\"none\" stroke=\"currentColor\" stroke-width=\"{w}\""

def group (attributes body : String) : String := s!"<g {attributes}>{body}</g>"

def renderCircle (r w : Float) (solid : Bool) : String :=
  let style := if solid then fill else stroke w
  s!"<circle r=\"{number r.abs}\" {style}/>"

/-- SVG sweep 1 runs counterclockwise in the reflected coordinate frame. -/
def renderArc (a b r w : Float) (solid : Bool) : String :=
  let radius := r.abs
  let d := b - a
  let sweep := d - 360 * (d / 360).floor
  if d == 0 then "" else
  if sweep == 0 then renderCircle radius w solid else
    let large := if sweep > 180 then "1" else "0"
    let style := if solid then fill else stroke w
    let start := if solid then "M0,0 L" else "M"
    let stop := if solid then " Z" else ""
    let path := s!"{start}{point (polar a radius)} A{number radius},{number radius} 0 {large} 1 {point (polar b radius)}{stop}"
    s!"<path d=\"{path}\" {style}/>"

mutual
  def render : Picture → String
    | .line ps => s!"<polyline points=\"{points ps}\" {stroke 0}/>"
    | .polygon ps => s!"<polygon points=\"{points ps}\" {fill}/>"
    | .text label =>
      s!"<text transform=\"scale(1 -1)\" font-family=\"sans-serif\" font-size=\"120\" {fill}>{escape label}</text>"
    | .pictures ps => renderLayers ps
    | .translate x y p => group s!"transform=\"translate({number x} {number y})\"" (render p)
    | .rotate a p => group s!"transform=\"rotate({number (-a)})\"" (render p)
    | .scale x y p => group s!"transform=\"scale({number x} {number y})\"" (render p)
    | .color c p =>
      let alpha := number (Color.clamp c.a)
      group s!"color=\"{rgb c}\" fill-opacity=\"{alpha}\" stroke-opacity=\"{alpha}\"" (render p)
    | .ring r w solid => renderCircle r w solid
    | .circularArc a b r w solid => renderArc a b r w solid

  def renderLayers : List Picture → String
    | [] => ""
    | p :: ps => render p ++ renderLayers ps
end

/-- Drawing the second group after the first preserves the full painting order. -/
theorem layers_append (ps qs : List Picture) :
    render (pictures (ps ++ qs)) = render (pictures ps) ++ render (pictures qs) := by
  change renderLayers (ps ++ qs) = renderLayers ps ++ renderLayers qs
  induction ps with
  | nil => simp [renderLayers]
  | cons p ps ih => simp only [List.cons_append, renderLayers, ih, String.append_assoc]

theorem layers_flatten (ps qs : List Picture) :
    render (pictures [pictures ps, pictures qs]) = render (pictures (ps ++ qs)) := by
  rw [layers_append]
  change render (pictures ps) ++ (render (pictures qs) ++ "") = _
  rw [String.append_empty]

theorem layers_singleton (p : Picture) : render (pictures [p]) = render p :=
  String.append_empty _

/-- A self-contained view with the plot centered and the y axis pointing up. -/
def display (title : String) (width height : Nat) (bg : Color) (p : Picture) : String :=
  let w := max 1 width
  let h := max 1 height
  let x := number (Float.ofNat w / 2)
  let y := number (Float.ofNat h / 2)
  s!"<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 {w} {h}\" role=\"img\" aria-label=\"{escape title}\">" ++
    s!"<title>{escape title}</title>" ++
    s!"<rect width=\"{w}\" height=\"{h}\" fill=\"{rgb bg}\" fill-opacity=\"{number (Color.clamp bg.a)}\"/>" ++
    group s!"color=\"black\" transform=\"translate({x} {y}) scale(1 -1)\"" (render p) ++ "</svg>"

end Svg

/-! ## A gallery of all 30 drawings, compiled from the expressions above -/

namespace Gallery

structure Example where
  title : String
  expression : String
  width : Nat
  height : Nat
  picture : Picture

def basics : List Example := [
  ⟨"Line", "line square", 300, 300, line square⟩,
  ⟨"Polygon", "polygon square", 300, 300, polygon square⟩,
  ⟨"Text", "text \"Figura\"", 800, 300, text "Figura"⟩]

def layers : List Example := [
  ⟨"Two squares", "twoSquares", 300, 300, twoSquares⟩,
  ⟨"Transforming text", "withTitle", 300, 300, withTitle⟩,
  ⟨"Red above green", "redOnGreen", 300, 300, redOnGreen⟩,
  ⟨"Green above red", "greenOnRed", 300, 300, greenOnRed⟩]

def shapes : List Example := [
  ⟨"Circle", "circle 100", 300, 300, circle 100⟩,
  ⟨"Disc", "circleSolid 100", 300, 300, circleSolid 100⟩,
  ⟨"Ring", "thickCircle 100 30", 300, 300, thickCircle 100 30⟩,
  ⟨"Closed line", "lineLoop trianglePath", 300, 300, lineLoop trianglePath⟩,
  ⟨"Arc", "arc 0 90 100", 300, 300, arc 0 90 100⟩,
  ⟨"Solid arc", "arcSolid 0 90 100", 300, 300, arcSolid 0 90 100⟩,
  ⟨"Wide arc", "thickArc 0 90 100 50", 300, 300, thickArc 0 90 100 50⟩,
  ⟨"Sector", "sectorWire 0 90 100", 300, 300, sectorWire 0 90 100⟩,
  ⟨"Centered outline", "rectangleWire 200 100", 300, 300, rectangleWire 200 100⟩,
  ⟨"Centered fill", "rectangleSolid 200 100", 300, 300, rectangleSolid 200 100⟩,
  ⟨"Upper outline", "rectangleUpperWire 200 100", 300, 300, rectangleUpperWire 200 100⟩,
  ⟨"Upper fill", "rectangleUpperSolid 200 100", 300, 300, rectangleUpperSolid 200 100⟩]

/-- The last three drawings need extra vertical space to show the outer rows. -/
def patterns : List Example := [
  ⟨"Concentric circles", "concentric", 300, 300, concentric⟩,
  ⟨"Translated circles", "shifted", 500, 300, shifted⟩,
  ⟨"Increasing radii", "growing", 500, 300, growing⟩,
  ⟨"Rotated squares", "rotated", 500, 300, rotated⟩,
  ⟨"Moving squares", "moving", 500, 300, moving⟩,
  ⟨"Square grid", "squareGrid", 500, 500, squareGrid⟩,
  ⟨"Eight spokes", "star", 500, 500, star⟩,
  ⟨"Expanding circles", "expanding", 500, 500, expanding⟩]

def scenes : List Example := [
  ⟨"Parabola", "parabola", 500, 500, parabola⟩,
  ⟨"Elephant", "elephant", 500, 300, elephant⟩,
  ⟨"Dinner plate", "meal", 500, 500, meal⟩]

def allExamples := basics ++ layers ++ shapes ++ patterns ++ scenes

theorem gallery_count : allExamples.length = 30 := rfl

def card (e : Example) : String :=
  "<figure><div>" ++ Svg.display e.title e.width e.height .white e.picture ++
    "</div><figcaption>" ++ Svg.escape e.title ++ "<code>" ++ Svg.escape e.expression ++
    "</code></figcaption></figure>"

def block (number title note : String) (examples : List Example) (columns : Nat) : String :=
  s!"<section><h2><span>{Svg.escape number}</span>{Svg.escape title}</h2>" ++
  s!"<p>{Svg.escape note}</p><div class=\"grid cols{columns}\">" ++
  String.join (examples.map card) ++ "</div></section>"

def header := r#"<!doctype html>
<html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Drawing in Lean 4 · Topic 25</title>
<style>
*{box-sizing:border-box}
body{margin:0;background:#f4f3ee;color:#192922;font:16px/1.5 system-ui,sans-serif}
main{width:min(1180px,92%);margin:auto;padding:3rem 0}
header{border-top:5px solid #184f40;padding-top:1rem}
header b,span,code{font:500 13px/1.45 ui-monospace,monospace;color:#12654e}
header b{letter-spacing:.11em;text-transform:uppercase}
h1,h2{font-family:Georgia,serif;font-weight:400;line-height:1.12;letter-spacing:-.032em}
h1{font-size:clamp(2.6rem,6vw,5.2rem);margin:.45rem 0}
h2{font-size:clamp(1.6rem,3vw,2.2rem);margin:0}
h2 span{display:inline-block;letter-spacing:0;margin-right:1rem;vertical-align:middle}
p{margin:.5rem 0 1.25rem;color:#485950;max-width:76ch}
section{margin-top:2.6rem;border-top:1px solid #bdc8be;padding-top:1.15rem;break-inside:avoid}
.grid{display:grid;gap:12px}
.cols3{grid-template-columns:repeat(3,minmax(0,1fr))}
.cols4{grid-template-columns:repeat(4,minmax(0,1fr))}
figure{margin:0;background:white;min-width:0;border:1px solid #dfe3dd;break-inside:avoid}
figure div{aspect-ratio:1.22;padding:12px}
svg{display:block;width:100%;height:100%;max-height:300px}
figcaption{padding:10px 14px 14px;border-top:1px solid #edf0ec;font-weight:600}
code{display:block;overflow-wrap:anywhere;font-size:12px;margin-top:3px}
footer{margin-top:2rem;font-size:14px}a{color:#12654e}
@media(max-width:850px){.cols4{grid-template-columns:repeat(2,minmax(0,1fr))}}
@media(max-width:640px){.cols3{grid-template-columns:1fr}main{padding-top:1.5rem}}
@media(max-width:440px){.cols4{grid-template-columns:1fr}}
</style></head>
<body><main><header><b>Topic 25 &nbsp; / &nbsp; Lean 4</b>
<h1>Drawing with Gloss</h1>
<p>Thirty pictures built from Lean expressions. The label under each drawing identifies the corresponding expression in Drawing.lean.</p></header>"#

def html : String := header ++
  block "§§ 9–10" "Functions and scenes"
    "The parabola joins 41 sample points. The elephant and dinner plate combine smaller shapes." scenes 3 ++
  block "§§ 3–4" "Points and paths"
    "The same path produces an outline or a solid square. Text starts at the center of the canvas." basics 3 ++
  block "§§ 5–6" "Transforms and layers"
    "The last shape in the list appears on top. Compare the overlap in the last two squares." layers 4 ++
  block "§ 7" "Predefined shapes"
    "Circular arcs run counterclockwise. An upper rectangle places its bottom edge on the horizontal axis." shapes 4 ++
  block "§ 8" "Patterns from lists"
    "Each expression maps a drawing over an arithmetic progression or a grid of coordinates." patterns 4 ++
  "<footer>Adapted from <a href=\"https://jaalonso.github.io/materias/PFconHaskell/temas/tema-25.html\">José A. Alonso Jiménez’s lecture notes</a>. All graphics are inline SVG.</footer></main></body></html>"

def write (file : System.FilePath := "gallery.html") : IO Unit := IO.FS.writeFile file html

end Gallery
end Topic25
