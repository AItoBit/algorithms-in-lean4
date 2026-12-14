import Init

/-!
# Topic 26 · Programming fractals

Based on José A. Alonso Jiménez's lecture notes.
https://jaalonso.github.io/materias/PFconHaskell/temas/tema-26.html

All drawings are finite approximations. A picture records the geometry of
one level and shares its smaller child. Counts are exact natural numbers.
The display backend converts floating-point coordinates to SVG.
-/

set_option autoImplicit false

namespace Topic26

structure Color where
  red : Float
  green : Float
  blue : Float

def green : Color := ⟨0, 255, 0⟩
def brown : Color := ⟨139, 100, 35⟩
def aquamarine : Color := ⟨0, 255, 127.5⟩

/-- Gloss mixes RGB components as a weighted root mean square.
The ratio of the incoming color to green is 1 to 0.1. -/
def greener (c : Color) : Color :=
  let mix := fun (x y : Float) => Float.sqrt ((10 * x * x + y * y) / 11)
  ⟨mix c.red 0, mix c.green 255, mix c.blue 0⟩

abbrev Point := Float × Float

inductive Shape where
  | polygon (color : Color) (vertices : List Point)
  | line (color : Color) (start finish : Point)

/-- Scale about the origin, rotate clockwise in degrees, then translate. -/
structure Placement where
  dx : Float
  dy : Float
  clockwise : Float
  scale : Float

inductive Picture where
  | leaf (shape : Shape)
  | layer (localShapes : List Shape) (copies : List Placement) (child : Picture)

/-- Count each occurrence in the expanded picture, including repeated uses. -/
def Picture.count : Picture → Nat
  | .leaf _ => 1
  | .layer shapes copies child => shapes.length + copies.length * child.count

/-! ## 2. A trunk, five branches and two recursive trees -/

def trunkShape (color : Color) : Shape :=
  .polygon color [(30, 0), (15, 300), (-15, 300), (-30, 0)]

def trunk : Picture := .leaf (trunkShape aquamarine)

def branches : List Placement :=
  [⟨0, 300, 0, 0.5⟩, ⟨0, 240, 20, 0.5⟩, ⟨0, 180, -20, 0.5⟩,
   ⟨0, 120, 40, 0.5⟩, ⟨0, 60, -40, 0.5⟩]

def trunkWithBranches : Picture :=
  .layer [trunkShape green] branches (.leaf (trunkShape green))

def iteratedTree : Picture := .layer [trunkShape green] branches trunkWithBranches

def grow (next : Color → Color) : Nat → Color → Picture
  | 0, color => .leaf (trunkShape color)
  | n + 1, color => .layer [trunkShape color] branches (grow next n (next color))

def tree (n : Nat) : Picture := grow id n green
def coloredTree (n : Nat) : Picture := grow greener n brown

theorem tree_one : tree 1 = trunkWithBranches := rfl
theorem tree_two : tree 2 = iteratedTree := rfl

theorem grow_step (next : Color → Color) (n : Nat) (c : Color) :
    (grow next (n + 1) c).count = 1 + 5 * (grow next n (next c)).count := rfl

/-- An exact geometric sum for all colors, with no division on naturals. -/
theorem grow_count (next : Color → Color) (n : Nat) (c : Color) :
    4 * (grow next n c).count + 1 = 5 ^ (n + 1) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [grow_step, Nat.pow_succ 5 (n + 1), ← ih (next c)]
    omega

theorem tree_count (n : Nat) : 4 * (tree n).count + 1 = 5 ^ (n + 1) :=
  grow_count id n green

theorem coloredTree_count (n : Nat) : (coloredTree n).count = (tree n).count := by
  have h : 4 * (coloredTree n).count + 1 = 5 ^ (n + 1) := grow_count greener n brown
  have k := tree_count n
  omega

/-! ## 3–4. Koch curve and snowflake -/

def kochLength : Float := 360
def kochHeight : Float := kochLength * Float.sqrt 3 / 6

def kochPieces : List Placement :=
  let s := kochLength
  [⟨0, 0, 0, 1/3⟩, ⟨s/3, 0, -60, 1/3⟩, ⟨s/2, kochHeight, 60, 1/3⟩,
   ⟨2*s/3, 0, 0, 1/3⟩]

def koch : Nat → Picture
  | 0 => .leaf (.line aquamarine (0, 0) (kochLength, 0))
  | n + 1 => .layer [] kochPieces (koch n)

def snowflake (n : Nat) : Picture :=
  let s := kochLength
  .layer [] [⟨0, 0, 0, 1⟩, ⟨s, 0, 120, 1⟩,
    ⟨s/2, -(s * Float.sqrt 3 / 2), -120, 1⟩] (koch n)

theorem koch_count (n : Nat) : (koch n).count = 4 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change 0 + 4 * (koch n).count = _
    rw [Nat.zero_add, ih, Nat.pow_succ, Nat.mul_comm]

theorem snowflake_count (n : Nat) : (snowflake n).count = 3 * 4 ^ n := by
  change 0 + 3 * (koch n).count = _
  rw [Nat.zero_add, koch_count]

/-! ## 5. Sierpiński triangle -/

def triangleLength : Float := 300

def sierpinski : Nat → Picture
  | 0 => let s := triangleLength
         .leaf (.polygon aquamarine [(0, 0), (s/2, s * Float.sqrt 3 / 2), (s, 0)])
  | n + 1 =>
    let s := triangleLength
    .layer [] [⟨0, 0, 0, 0.5⟩, ⟨s/2, 0, 0, 0.5⟩,
      ⟨s/4, s * Float.sqrt 3 / 4, 0, 0.5⟩] (sierpinski n)

theorem sierpinski_count (n : Nat) : (sierpinski n).count = 3 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change 0 + 3 * (sierpinski n).count = _
    rw [Nat.zero_add, ih, Nat.pow_succ, Nat.mul_comm]

/-! ## 6. The paper-folding dragon exercise -/

/-- Two scaled copies start at opposite endpoints and meet at (150, 150).
The second copy is traversed backwards when following the curve. -/
def dragon : Nat → Picture
  | 0 => .leaf (.line aquamarine (0, 0) (300, 0))
  | n + 1 =>
    let s := 1 / Float.sqrt 2
    .layer [] [⟨0, 0, -45, s⟩, ⟨300, 0, -135, s⟩] (dragon n)

theorem dragon_count (n : Nat) : (dragon n).count = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change 0 + 2 * (dragon n).count = _
    rw [Nat.zero_add, ih, Nat.pow_succ, Nat.mul_comm]

/-! ## SVG output

Each layer refers to its child through SVG reuse. Only the numeric geometry
and colors are converted to strings. All primitive counts refer to the
expanded drawing, not the number of tags in the file.
-/

def Color.css (c : Color) : String :=
  let byte := fun (x : Float) => x.round.toUInt32
  s!"rgb({byte c.red},{byte c.green},{byte c.blue})"

private def coords (p : Point) : String := s!"{p.1},{p.2}"

def Shape.svg : Shape → String
  | .polygon c ps =>
    s!"<polygon fill='{c.css}' points='{String.intercalate " " (ps.map coords)}'/>"
  | .line c a b =>
    s!"<line stroke='{c.css}' stroke-width='1.5' vector-effect='non-scaling-stroke' " ++
    s!"stroke-linecap='round' x1='{a.1}' y1='{a.2}' x2='{b.1}' y2='{b.2}'/>"

def Placement.svg (p : Placement) (childId : String) : String :=
  s!"<use href='#{childId}' transform='translate({p.dx} {p.dy}) " ++
  s!"rotate({-p.clockwise}) scale({p.scale})'/>"

/-- Rotate with the opposite sign because positive SVG rotation in the
local, y-up frame is counterclockwise, whereas Gloss uses clockwise angles. -/
def Picture.defs : Picture → String → String
  | .leaf shape, key => s!"<g id='{key}'>{shape.svg}</g>"
  | .layer shapes copies child, key =>
    let sub := key ++ "c"
    child.defs sub ++ s!"<g id='{key}'>" ++ String.join (shapes.map Shape.svg) ++
      String.join (copies.map (fun p => p.svg sub)) ++ "</g>"

structure Drawing where
  title : String
  unit : String
  width : Nat
  height : Nat
  offset : Point
  picture : Picture

def Drawing.svg (d : Drawing) (key : String) : String :=
  let x := d.width / 2
  let y := d.height / 2
  s!"<svg xmlns='http://www.w3.org/2000/svg' viewBox='-{x} -{y} {d.width} {d.height}' " ++
    s!"role='img' aria-label='{d.title}'><defs>{d.picture.defs key}</defs>" ++
    s!"<g transform='scale(1 -1) translate({d.offset.1} {d.offset.2})'>" ++
    s!"<use href='#{key}'/></g></svg>"

def treeDrawing (name : String) (p : Picture) : Drawing :=
  ⟨name, "trunk", 700, 800, (0, -300), p⟩

def drawings (n : Nat) : List Drawing :=
  [treeDrawing "Branching tree" (tree n), treeDrawing "Color progression" (coloredTree n),
   ⟨"Koch curve", "segment", 500, 500, (-kochLength/2, -kochHeight), koch n⟩,
   ⟨"Koch snowflake", "segment", 500, 500, (-kochLength/2, kochHeight), snowflake n⟩,
   ⟨"Sierpiński triangle", "triangle", 500, 500, (-150, -125), sierpinski n⟩,
   ⟨"Paper-folding dragon", "segment", 500, 500, (-125, -75), dragon n⟩]

/-- The three hand-constructed tree examples from §§2.1–2.3. -/
def earlyTrees : List Drawing :=
  [treeDrawing "Single trunk" trunk, treeDrawing "Five branches" trunkWithBranches,
   treeDrawing "Second iteration" iteratedTree]

/-! ## Standalone gallery with a shared step selector -/

private def panel (key : String) (i : Nat) (d : Drawing) : String :=
  let n := d.picture.count
  let suffix := if n == 1 then "" else "s"
  s!"<figure>{d.svg (key ++ "-" ++ toString i)}<figcaption>" ++
    s!"<strong>{d.title}</strong><span>{n} {d.unit}{suffix}</span></figcaption></figure>"

private def galleryFrame (n : Nat) : String :=
  let key := s!"step-{n}"
  s!"<template id='{key}'>" ++ String.join ((drawings n).mapIdx (panel key)) ++ "</template>"

private def galleryHeader : String := r##"<!doctype html>
<html lang="en"><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Fractals in Lean 4 · Topic 26</title>
<style>
*{box-sizing:border-box}
body{margin:0;color:#eaf5ee;background:#101917;font:16px/1.5 system-ui,sans-serif}
main{width:min(1160px,94%);margin:0 auto;padding:36px 0}
header,nav,figcaption{display:flex;align-items:center;justify-content:space-between;gap:12px}
header{margin-bottom:20px;flex-wrap:wrap}
small,nav span{font:600 12px ui-monospace,monospace;text-transform:uppercase;letter-spacing:.13em;color:#93dac2}
h1{font-size:clamp(28px,4vw,48px);font-weight:550;letter-spacing:-.04em;line-height:1.15;margin:6px 0 0}
button{color:#def4eb;background:#22312d;border:1px solid #394f48;border-radius:6px;
  min-width:36px;height:40px;font:600 16px ui-monospace,monospace;cursor:pointer}
button:hover{border-color:#86e9c5}
button[aria-pressed=true]{background:#99fcd0;color:#102f24;border-color:#99fcd0}
button:focus-visible,summary:focus-visible{outline:2px solid white;outline-offset:3px}
nav{gap:6px;max-width:100%}nav span{margin-right:8px}
section{display:grid;grid-template-columns:repeat(3,minmax(0,1fr));gap:16px}
figure{margin:0;background:#1a2622;border-radius:12px;overflow:hidden}
svg{display:block;width:100%;height:auto;aspect-ratio:1.25;background:#000}
figcaption{padding:12px 14px;flex-wrap:wrap;gap:3px 8px}
strong{font-size:15px;font-weight:550}
figcaption span{color:#a7c7bc;font:13px ui-monospace,monospace}
summary{cursor:pointer;font-weight:550;color:#a6e8d0;padding:16px 0}
details{margin-top:14px;border-top:1px solid #30433d}
footer{color:#a7c7bc;font-size:14px;margin-top:12px}
a{color:inherit}
@media(max-width:900px){section{grid-template-columns:repeat(2,minmax(0,1fr))}}
@media(max-width:580px){main{padding-top:20px}section{grid-template-columns:1fr}nav{width:100%}button{min-width:0;flex:1}nav span{margin:0}}
</style>
<main>
<header><div><small>Topic 26 · Lean 4</small><h1>Fractals by iteration</h1></div>
<nav aria-label="Iteration"><span>Step</span>
"##

private def galleryFooter : String := r##"
</section></details>
<footer>Counts include every copy in the drawing. The trees use five half-size branches at each level.
<a href="https://jaalonso.github.io/materias/PFconHaskell/temas/tema-26.html">Original lecture notes</a>
by José A. Alonso Jiménez.</footer>
</main>
<script>
const buttons = Array.from(document.querySelectorAll('button'));
const gallery = document.getElementById('gallery');
function show(n) {
  const frame = document.getElementById('step-' + n);
  gallery.replaceChildren(frame.content.cloneNode(true));
  buttons.forEach((b, i) => b.setAttribute('aria-pressed', String(n === i)));
}
buttons.forEach((b, i) => {
  b.addEventListener('click', () => show(i));
  b.addEventListener('keydown', e => {
    if (e.key !== 'ArrowLeft' && e.key !== 'ArrowRight') return;
    const j = (i + (e.key === 'ArrowLeft' ? 6 : 1)) % 7;
    buttons[j].focus();
    show(j);
  });
});
show(4);
</script>
</html>
"##

/-- The browser only selects precomputed drawings. Lean generates every SVG. -/
def gallery : String :=
  let steps := List.range 7
  galleryHeader ++ String.join (steps.map fun n => s!"<button>{n}</button>") ++
  "</nav></header><section id='gallery' aria-live='polite'></section>" ++
  "<noscript>Enable JavaScript to switch steps.</noscript>" ++
  String.join (steps.map galleryFrame) ++
  "<details><summary>How the tree starts</summary><section>" ++
  String.join (earlyTrees.mapIdx (panel "tree")) ++ galleryFooter

end Topic26
