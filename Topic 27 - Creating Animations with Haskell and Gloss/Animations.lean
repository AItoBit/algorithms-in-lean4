import Init

/-!
# Topic 27 · Creating animations with Haskell and Gloss

Adapted from José A. Alonso Jiménez's lecture notes.
https://jaalonso.github.io/materias/PFconHaskell/temas/tema-27.html

Each scene uses seconds, degrees and Gloss coordinates (origin at the centre,
positive y up, clockwise angles). Lean can evaluate the scene at a given time
or compile the same expression tree into a self-contained Canvas animation.
-/

set_option autoImplicit false

namespace Topic27

/-! ## Signals and pictures -/

inductive Signal where
  | num (value : Float)
  | pi
  | time
  | add (x y : Signal)
  | mul (x y : Signal)
  | div (x y : Signal)
  | sin (x : Signal)
  | cos (x : Signal)
  | log (x : Signal)
  | abs (x : Signal)

instance (n : Nat) : OfNat Signal n := ⟨.num n.toFloat⟩
instance : Add Signal := ⟨.add⟩
instance : Mul Signal := ⟨.mul⟩
instance : Div Signal := ⟨.div⟩
instance : Neg Signal := ⟨fun x => .mul (.num (-1.0)) x⟩

def Signal.atTime (t : Float) : Signal → Float
  | .num x => x
  | .pi => 3.141592653589793
  | .time => t
  | .add x y => x.atTime t + y.atTime t
  | .mul x y => x.atTime t * y.atTime t
  | .div x y => x.atTime t / y.atTime t
  | .sin x => (x.atTime t).sin
  | .cos x => (x.atTime t).cos
  | .log x => (x.atTime t).log
  | .abs x => (x.atTime t).abs

inductive Color where
  | clear | black | white | gray | green | red | blue | cyan | glass | rim
  deriving DecidableEq

/-- The parameter is a symbolic signal before sampling and a Float afterwards.
A reuse node denotes the *previous* recursion level, never the current level. -/
inductive Picture (A : Type) where
  | blank
  | reuse
  | box (width height : A) (fill edge : Color)
  | circle (radius : A) (fill edge : Color)
  | line (x y : A) (color : Color)
  | label (elapsed : A)
  | over (back front : Picture A)
  | move (x y : A) (child : Picture A)
  | turn (degrees : A) (child : Picture A)
  | scale (ratio : A) (child : Picture A)

abbrev Art := Picture Signal

namespace Picture

variable {A B : Type}

def map (f : A → B) : Picture A → Picture B
  | .blank => .blank
  | .reuse => .reuse
  | .box w h c e => .box (f w) (f h) c e
  | .circle r c e => .circle (f r) c e
  | .line x y c => .line (f x) (f y) c
  | .label t => .label (f t)
  | .over p q => .over (p.map f) (q.map f)
  | .move x y p => .move (f x) (f y) (p.map f)
  | .turn d p => .turn (f d) (p.map f)
  | .scale k p => .scale (f k) (p.map f)

def plug (previous : Picture A) : Picture A → Picture A
  | .reuse => previous
  | .over p q => .over (plug previous p) (plug previous q)
  | .move x y p => .move x y (plug previous p)
  | .turn d p => .turn d (plug previous p)
  | .scale k p => .scale k (plug previous p)
  | p => p

inductive Kind where
  | boxes | circles | lines | labels | references
  deriving DecidableEq

def count (k : Kind) : Picture A → Nat
  | .blank => 0
  | .reuse => if k = .references then 1 else 0
  | .box .. => if k = .boxes then 1 else 0
  | .circle .. => if k = .circles then 1 else 0
  | .line .. => if k = .lines then 1 else 0
  | .label .. => if k = .labels then 1 else 0
  | .over p q => p.count k + q.count k
  | .move _ _ p | .turn _ p | .scale _ p => p.count k

theorem count_map (p : Picture A) (f : A → B) (k : Kind) :
    (p.map f).count k = p.count k := by
  induction p <;> simp_all [map, count]

theorem count_plug (p previous : Picture A) (k : Kind) (hk : k ≠ .references) :
    (plug previous p).count k = p.count k + p.count .references * previous.count k := by
  induction p <;> simp_all [plug, count, Nat.add_mul] <;> omega

/-- Expand a stack of layer templates from the smallest subpicture outward. -/
def expand : List (Picture A) → Picture A
  | [] => .blank
  | p :: ps => plug (expand ps) p

theorem references_plug (p prev : Picture A) (h : prev.count .references = 0) :
    (plug prev p).count .references = 0 := by
  induction p <;> simp_all [plug, count]

theorem references_expand (ps : List (Picture A)) : (expand ps).count .references = 0 := by
  induction ps with
  | nil => rfl
  | cons p _ ih => exact references_plug p _ ih

end Picture

structure Scene where
  title : String
  summary : String
  width : Nat := 1800
  height : Nat := 820
  background : Color := .green
  layers : List Art

/-- Evaluate any animation at an arbitrary time, in seconds. -/
def Scene.frame (s : Scene) (t : Float) : Picture Float :=
  (Picture.expand s.layers).map (Signal.atTime t)

theorem Scene.count_frame (s : Scene) (t : Float) (k : Picture.Kind) :
    (s.frame t).count k = (Picture.expand s.layers).count k :=
  Picture.count_map _ _ _

theorem Scene.frame_closed (s : Scene) (t : Float) : (s.frame t).count .references = 0 :=
  (s.count_frame t .references).trans (Picture.references_expand s.layers)

/-! ## 1–5. Elementary motions and a clock -/

open Signal (time pi)

def rotatingSquare : Scene where
  title := "Rotating square"
  summary := "The square turns clockwise at 60° per second."
  width := 500
  height := 500
  layers := [.turn (60 * time) (.box 100 100 .black .clear)]

def slidingCircle : Scene where
  title := "Moving circle"
  summary := "The centre crosses the origin at 18 s and leaves the window at 36 s."
  layers := [.move (50 * time + (-900)) 0 (.circle 25 .red .clear)]

def changingRadius : Scene where
  title := "Changing radius"
  summary := "The radius follows the absolute value of 800 sin(t / 4)."
  layers := [.circle (.abs (800 * .sin (time / 4))) .clear .black]

def orbit : Scene where
  title := "Circular orbit"
  summary := "A point 400 units from the centre completes one orbit every six seconds."
  layers := [.turn (60 * time) (.move 400 0 (.circle 10 .black .clear))]

def clock : Scene where
  title := "Clock hands"
  summary := "The minute hand turns 0.1° per second. The second hand turns 6°."
  layers := [.over (.circle 250 .gray .clear)
    (.over (.turn (.num 0.1 * time) (.line 0 250 .black))
           (.turn (6 * time) (.line 0 250 .black)))]

/-! ## 6. A branching tree with transparent trunks -/

def treeLayers : Nat → List Art
  | 0 => []
  | n+1 =>
    let angle := 200 * Signal.sin time / Signal.num (n+1).toFloat
    let trunk : Art := .move 0 150 (.box 20 300 .glass .rim)
    let left : Art := .move 0 30 (.turn angle (.scale (.num 0.9) .reuse))
    let right : Art := .move 0 70 (.turn (-angle) (.scale (.num 0.8) .reuse))
    .over trunk (.over left right) :: treeLayers n

def tree : Scene where
  title := "Branching tree"
  summary := "Seven levels of transparent branches sway over three fixed red bars."
  background := .blue
  layers :=
    let bar : Art := .box 400 100 .red .white
    let bars := Picture.over (.move 0 150 bar) (.over bar (.move 0 (-150) bar))
    .over bars (.move 0 (-150) .reuse) :: treeLayers 7

theorem tree_size (n : Nat) : (Picture.expand (treeLayers n)).count .boxes + 1 = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [treeLayers, Picture.expand, Nat.pow_succ]
    simp [Picture.plug, Picture.count]
    omega

/-! ## 7. A clock fractal with three rotating subpictures per level -/

def clockLayers : Nat → List Art
  | 0 => []
  | n+1 =>
    let depth := n+1
    let a := 1 / Signal.sin (pi / 3)
    let b := a * Signal.cos (pi / 3)
    let speed : Signal := if depth % 2 = 0 then 50 else -50
    let angle := speed * time * Signal.log (.num (depth + 1).toFloat)
    let stamp : Art :=
      if depth > 2 then .move (.num (-0.15)) 1 (.scale (.num 0.001) (.label time))
      else .blank
    let face : Art := .over (.circle 1 .clear .white)
      (.over (.scale (a / .num 2.5) .reuse) stamp)
    let group := fun x y d => Picture.move x y (.turn d face)
    let spokes : Art := .over (.line 0 a .white)
      (.over (.line 1 (-b) .white) (.line (-1) (-b) .white))
    .over spokes (.over (group 0 a angle)
      (.over (group 1 (-b) (-angle)) (group (-1) (-b) angle))) :: clockLayers n

def clockFractal : Scene where
  title := "Clock fractal"
  summary := "Five levels of three-way symmetry produce 363 circles rotating at alternating speeds."
  background := .black
  layers := .scale 110 (.turn (time * 2 * pi) .reuse) :: clockLayers 5

theorem clock_size (n : Nat) :
    2 * (Picture.expand (clockLayers n)).count .circles + 3 = 3 ^ (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [clockLayers, Picture.expand, Nat.pow_succ 3 (n+1)]
    dsimp only
    by_cases h : 2 < n+1 <;> simp [Picture.plug, Picture.count, h] <;> omega

def scenes : List Scene :=
  [rotatingSquare, slidingCircle, changingRadius, orbit, clock, tree, clockFractal]

theorem seven_scenes : scenes.length = 7 := rfl

theorem tree_frame_boxes (t : Float) : (tree.frame t).count .boxes = 130 := by
  rw [Scene.count_frame]
  change 3 + (Picture.expand (treeLayers 7)).count .boxes = 130
  have h := tree_size 7
  omega

theorem fractal_frame_circles (t : Float) : (clockFractal.frame t).count .circles = 363 := by
  rw [Scene.count_frame]
  change (Picture.expand (clockLayers 5)).count .circles = 363
  have h := clock_size 5
  omega

/-! ## Canvas code generation

Compilation emits one drawing function per recursion level. Each child
invokes the preceding level, sharing code rather than unrolling the tree.
The page uses no external scripts, fonts or other network resources.
-/

namespace Browser

private def expr : Signal → String
  | .num x => "(" ++ toString x ++ ")"
  | .pi => "Math.PI"
  | .time => "t"
  | .add x y => "(" ++ expr x ++ "+" ++ expr y ++ ")"
  | .mul x y => "(" ++ expr x ++ "*" ++ expr y ++ ")"
  | .div x y => "(" ++ expr x ++ "/" ++ expr y ++ ")"
  | .sin x => "Math.sin(" ++ expr x ++ ")"
  | .cos x => "Math.cos(" ++ expr x ++ ")"
  | .log x => "Math.log(" ++ expr x ++ ")"
  | .abs x => "Math.abs(" ++ expr x ++ ")"

private def paint : Color → String
  | .clear => "null"
  | .black => "'#000'"
  | .white => "'#fff'"
  | .gray => "'#ccc'"
  | .green => "'#0f0'"
  | .red => "'#f00'"
  | .blue => "'#00f'"
  | .cyan => "'#0ff'"
  | .glass => "'rgba(0,255,0,0.5)'"
  | .rim => "'rgb(30%,30%,100%)'"

private def draw (prev : Nat) : Art → String
  | .blank => ""
  | .reuse => s!"d{prev}(t);"
  | .box w h f e => s!"box({expr w},{expr h},{paint f},{paint e});"
  | .circle r f e => s!"circle({expr r},{paint f},{paint e});"
  | .line x y c => s!"line({expr x},{expr y},{paint c});"
  | .label t => s!"stamp({expr t});"
  | .over p q => draw prev p ++ draw prev q
  | .move x y p => s!"ctx.save();ctx.translate({expr x},{expr y});{draw prev p}ctx.restore();"
  | .turn d p => s!"ctx.save();ctx.rotate(-{expr d}*Math.PI/180);{draw prev p}ctx.restore();"
  | .scale k p => s!"ctx.save();ctx.scale({expr k},{expr k});{draw prev p}ctx.restore();"

private def compile (s : Scene) : String :=
  let layers := s.layers.reverse.zipIdx.map fun (p, i) =>
    s!"function d{i+1}(t)" ++ "{" ++ draw i p ++ "}\n"
  "{title:" ++ reprStr s.title ++ ",summary:" ++ reprStr s.summary ++
  s!",w:{s.width},h:{s.height},bg:{paint s.background},draw:(()=>" ++
  "{function d0(t){}\n" ++ String.join layers ++
  s!"return d{s.layers.length}" ++ "})()}"

private def header : String := r###"<!doctype html>
<html lang="en">
<head>
<meta charset="UTF-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Motion studies · Topic 27</title>
<style>
*{box-sizing:border-box}
:root{color-scheme:dark;--page:#10161b;--panel:#192126;--ink:#f4f6f5;--dim:#b3bfc5;--line:#34434b;--mint:#9ae6cc}
body{margin:0;background:var(--page);color:var(--ink);font:15px/1.5 system-ui,sans-serif}
main{width:min(1480px,94%);margin:clamp(16px,4vh,52px) auto}
header,footer,.title,.controls{display:flex;align-items:center;justify-content:space-between;gap:14px}
header{padding-bottom:18px;border-bottom:1px solid var(--line)}
h1,h2,p{margin:0}
h1{font-size:clamp(25px,3vw,37px);letter-spacing:-.04em;font-weight:600}
h2{font-size:clamp(21px,2.4vw,27px);font-weight:550;letter-spacing:-.025em}
.small,output{font:13px/1.5 ui-monospace,monospace;font-variant-numeric:tabular-nums}
.small{color:var(--mint);letter-spacing:.08em;text-transform:uppercase}
.layout{display:grid;grid-template-columns:clamp(190px,19%,260px) minmax(0,1fr);gap:clamp(18px,3vw,44px);margin:26px 0}
nav{display:flex;flex-direction:column;gap:6px;align-self:start}
button{color:var(--ink);background:var(--panel);border:1px solid transparent;cursor:pointer;font:inherit;border-radius:8px;white-space:nowrap;padding:9px 14px}
button:hover{border-color:var(--mint)}
nav button{padding:14px 12px;text-align:left;background:transparent}
nav button span{font:13px ui-monospace,monospace;color:var(--dim);margin-right:12px}
nav button[aria-pressed=true]{color:var(--mint);background:#19362f}
nav button[aria-pressed=true] span{color:var(--mint)}
button:focus-visible,input:focus-visible{outline:2px solid var(--mint);outline-offset:3px}
#caption,footer,.meta{color:var(--dim)}
#caption{margin:6px 0 16px}
#holder{border-radius:8px;overflow:hidden;background:#080b0f;display:grid;place-items:center;aspect-ratio:1800/820}
canvas{display:block;width:100%;height:100%;object-fit:contain;min-width:0;min-height:0}
#holder.square canvas{width:auto;height:100%;aspect-ratio:1/1}
.controls{margin:16px 0;gap:10px}
#toggle{background:var(--mint);color:#132723;min-width:81px;font-weight:600}
output{min-width:75px;text-align:right}
input{width:100%;min-width:0;accent-color:var(--mint);cursor:pointer}
footer{padding-top:16px;border-top:1px solid var(--line);font-size:13px;flex-wrap:wrap}
a{color:var(--mint);text-decoration:none}a:hover{text-decoration:underline}
@media(max-width:850px){
.layout{display:flex;flex-direction:column;gap:15px;margin-top:15px}
nav{width:100%;display:grid;grid-template-columns:repeat(auto-fit,minmax(149px,1fr));gap:4px}
nav button{padding:8px 6px;font-size:13px}
nav button span{font-size:11px;margin-right:6px}
}
@media(max-width:550px){
.small,output{font-size:11px}
.meta{font-size:12px}
.controls{flex-wrap:wrap}
input{order:-1;flex:0 0 100%}
output{margin-left:auto}
#caption{font-size:14px}
#holder.square{aspect-ratio:1}
}
</style>
</head>
<body>
<main>
<header><h1>Motion studies</h1><span class="small">Lean 4 &nbsp; / &nbsp; Topic 27</span></header>
<div class="layout">
<nav id="list" aria-label="Choose an animation"></nav>
<section>
<div class="title"><h2 id="title"></h2><span id="dimensions" class="meta"></span></div>
<p id="caption"></p>
<div id="holder"><canvas id="canvas" role="img"></canvas></div>
<div class="controls">
<button id="toggle" type="button">Pause</button>
<button id="restart" type="button">Restart</button>
<input aria-label="Elapsed seconds" type="range" min="0" max="60" step="0.01" value="0" id="time">
<output for="time" id="clock">0.00 s</output>
</div>
</section>
</div>
<footer><span>Time in seconds · Angles in degrees · Positive y points up</span>
<a href="https://jaalonso.github.io/materias/PFconHaskell/temas/tema-27.html">José A. Alonso Jiménez · Lecture notes ↗</a></footer>
</main>
<script>
'use strict';
const gallery=[
"###

private def footer : String := r###"
];
const byId=id=>document.getElementById(id);
const canvas=byId('canvas'),ctx=canvas.getContext('2d',{alpha:false});
const slider=byId('time'),toggle=byId('toggle'),timer=byId('clock');
function paint(fill,edge){
  if(fill){ctx.fillStyle=fill;ctx.fill()}
  if(edge){
    const m=ctx.getTransform();
    ctx.lineWidth=1.5/Math.hypot(m.a,m.b);
    ctx.strokeStyle=edge;ctx.stroke()
  }
}
function box(w,h,fill,edge){ctx.beginPath();ctx.rect(-w/2,-h/2,w,h);paint(fill,edge)}
function circle(r,fill,edge){ctx.beginPath();ctx.arc(0,0,r,0,2*Math.PI);paint(fill,edge)}
function line(x,y,edge){ctx.beginPath();ctx.moveTo(0,0);ctx.lineTo(x,y);paint(null,edge)}
function stamp(t){
  ctx.save();ctx.scale(1,-1);ctx.fillStyle='#0ff';ctx.font='120px monospace';
  ctx.fillText(t.toFixed(2),0,0);ctx.restore()
}
let selected,elapsed=0,previous=performance.now(),playing=!matchMedia('(prefers-reduced-motion: reduce)').matches;
const buttons=gallery.map((s,i)=>{
  const b=document.createElement('button'),n=document.createElement('span');
  b.type='button';n.textContent=String(i+1).padStart(2,'0');
  b.append(n,s.title);b.addEventListener('click',()=>select(i));byId('list').append(b);return b
});
function render(){
  const s=gallery[selected];
  ctx.setTransform(1,0,0,1,0,0);ctx.fillStyle=s.bg;ctx.fillRect(0,0,s.w,s.h);
  ctx.setTransform(1,0,0,-1,s.w/2,s.h/2);
  s.draw(elapsed);
  if(elapsed>Number(slider.max)) slider.max=String(60*Math.ceil(elapsed/60));
  slider.value=String(elapsed);timer.value=elapsed.toFixed(2)+' s';
  toggle.textContent=playing?'Pause':'Play'
}
function select(i){
  selected=i;elapsed=0;previous=performance.now();slider.max='60';
  const s=gallery[i];
  canvas.width=s.w;canvas.height=s.h;
  byId('holder').classList.toggle('square',s.w===s.h);
  byId('title').textContent=s.title;byId('caption').textContent=s.summary;
  byId('dimensions').textContent=s.w+' × '+s.h;
  canvas.setAttribute('aria-label',s.title+'. '+s.summary);
  buttons.forEach((b,j)=>b.setAttribute('aria-pressed',String(i===j)));
  render()
}
function tick(now){
  if(playing&&!document.hidden){elapsed+=Math.max(0,now-previous)/1000;render()}
  previous=now;requestAnimationFrame(tick)
}
toggle.onclick=()=>{playing=!playing;previous=performance.now();render()};
byId('restart').onclick=()=>select(selected);
slider.oninput=()=>{playing=false;elapsed=Number(slider.value);render()};
document.addEventListener('visibilitychange',()=>{previous=performance.now()});
select(6);requestAnimationFrame(tick);
</script>
</body>
</html>
"###

def galleryHtml : String := header ++ String.intercalate ",\n" (scenes.map compile) ++ footer

end Browser
end Topic27
