import Std

/-!
# Topic 24 · Dynamic programming

Based on José A. Alonso Jiménez's lecture notes.
https://jaalonso.github.io/materias/PFconHaskell/temas/tema-24.html

The order of evaluation is explicit. Rows are indexed by the subproblem size,
so every dependency is available before the next row is computed.
-/
set_option autoImplicit false
namespace Topic24
universe u
variable {α : Type u}

/-! ## 1. Bottom-up tabulation -/

/-- Build indices 0 through n-1. The step can inspect all earlier results. -/
def dynamic (step : Array α → Nat → α) : Nat → Array α
  | 0 => #[]
  | n+1 =>
    let previous := dynamic step n
    previous.push (step previous n)

@[simp] theorem dynamic_size (step : Array α → Nat → α) (n : Nat) :
    (dynamic step n).size = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [dynamic, Array.size_push, ih]

/-- Every stored result is the value of its own step on the preceding table. -/
theorem dynamic_get (step : Array α → Nat → α) {i n : Nat} (h : i < n) :
    (dynamic step n)[i]? = some (step (dynamic step i) i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [dynamic, Array.getElem?_push, dynamic_size]
    split
    · next eq => subst i; rfl
    · exact ih (by omega)

/-- Induction rule for refining a recursive specification to a table. -/
theorem dynamic_spec (step : Array α → Nat → α) (spec : Nat → α)
    (correct : ∀ i t, (∀ j < i, t[j]? = some (spec j)) → step t i = spec i)
    {i n : Nat} (h : i < n) : (dynamic step n)[i]? = some (spec i) := by
  induction i using Nat.strongRecOn generalizing n with
  | ind i ih =>
    rw [dynamic_get step h, correct i _ (fun j hj => ih j hj hj)]

/-! ## 2. Three Fibonacci algorithms -/

def fibR : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n+2 => fibR (n+1) + fibR n

def fibStep (t : Array Nat) : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n+2 => t.getD (n+1) 0 + t.getD n 0

def fib (n : Nat) : Nat := (dynamic fibStep (n+1)).getD n 0

theorem fib_table {i n : Nat} (h : i < n) :
    (dynamic fibStep n)[i]? = some (fibR i) := by
  refine dynamic_spec fibStep fibR ?_ h
  intro i t prev
  match i with
  | 0 => rfl
  | 1 => rfl
  | k+2 =>
    simp only [fibStep, Array.getD_eq_getD_getElem?, prev (k+1) (by omega),
      prev k (by omega), Option.getD_some, fibR]

theorem fib_correct (n : Nat) : fib n = fibR n := by
  rw [fib, Array.getD_eq_getD_getElem?, fib_table (Nat.lt_succ_self _)]
  rfl

/-- Two consecutive entries of the infinite stream, evaluated on demand. -/
def fibPair : Nat → Nat × Nat
  | 0 => (0,1)
  | n+1 => let (a,b) := fibPair n; (b,b+a)

def fibStream (i : Nat) := (fibPair i).1
def fibs (count : Nat) := (List.range count).map fibStream

theorem fibPair_correct (n : Nat) : fibPair n = (fibR n, fibR (n+1)) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fibPair, ih]; rfl

theorem fibStream_correct (n : Nat) : fibStream n = fib n := by
  rw [fib_correct, fibStream, fibPair_correct]

/-! ## 3. Matrix-chain multiplication

Use one-based matrix labels. Index (i,s) denotes the s+1 matrices
starting at i. A split after i+k uses spans k and s-k-1.
-/

inductive Chain where
  | matrix (i : Nat)
  | product (left right : Chain)
  deriving DecidableEq, Repr, Inhabited

def Chain.render : Chain → String
  | .matrix i => "A" ++ toString i
  | .product a b => "(" ++ a.render ++ "*" ++ b.render ++ ")"

instance : ToString Chain := ⟨Chain.render⟩

structure Plan where
  cost : Nat
  split : Nat
  chain : Chain
  deriving DecidableEq, Repr, Inhabited

/-- Prefer the leftmost split on ties. -/
def cheaper (a b : Plan) : Plan := if a.cost ≤ b.cost then a else b

def combine (ds : Array Nat) (i k j : Nat) (a b : Plan) : Plan :=
  ⟨a.cost + b.cost + ds.getD (i-1) 0 * ds.getD k 0 * ds.getD j 0,
    k, .product a.chain b.chain⟩

/-- A nonempty minimum with a proof that every candidate is considered. -/
def best (f : Nat → Plan) : Nat → Plan
  | 0 => f 0
  | k+1 => cheaper (best f k) (f (k+1))

theorem best_le (f : Nat → Plan) {k m : Nat} (h : k ≤ m) :
    (best f m).cost ≤ (f k).cost := by
  induction m with
  | zero => have : k = 0 := by omega
            subst k; exact Nat.le_refl _
  | succ m ih =>
    rw [best, cheaper]
    by_cases hk : k = m+1
    · subst k; split <;> omega
    · have := ih (by omega)
      split <;> omega

theorem best_attained (f : Nat → Plan) (m : Nat) :
    ∃ k ≤ m, best f m = f k := by
  induction m with
  | zero => exact ⟨0, Nat.le_refl 0, rfl⟩
  | succ m ih =>
    rw [best, cheaper]
    split
    · obtain ⟨k,hk,h⟩ := ih
      exact ⟨k,by omega,h⟩
    · exact ⟨m+1,Nat.le_refl _,rfl⟩

theorem best_congr (f g : Nat → Plan) (m : Nat) (h : ∀ k ≤ m, f k = g k) :
    best f m = best g m := by
  induction m with
  | zero => exact h 0 (Nat.le_refl _)
  | succ m ih =>
    rw [best, best, ih (fun k hk => h k (by omega)), h (m+1) (Nat.le_refl _)]

def direct (ds : Array Nat) (i : Nat) (span : Nat) : Plan :=
  match span with
  | 0 => ⟨0,i,.matrix i⟩
  | m+1 => best (fun k => if _h : k ≤ m then
      combine ds i (i+k) (i+m+1) (direct ds i k) (direct ds (i+k+1) (m-k))
    else default) m
termination_by span
decreasing_by all_goals omega

abbrev PlanTable := Array (Array Plan)

def cell (t : PlanTable) (i s : Nat) : Plan :=
  (t.getD s #[]).getD i default

def planStep (ds : Array Nat) (t : PlanTable) (s : Nat) : Array Plan :=
  Array.ofFn fun i : Fin (ds.size - s) =>
    match s with
    | 0 => ⟨0,i.val,.matrix i.val⟩
    | m+1 => best (fun k =>
        combine ds i.val (i.val+k) (i.val+m+1) (cell t i.val k)
          (cell t (i.val+k+1) (m-k))) m

def planTable (ds : Array Nat) := dynamic (planStep ds) (ds.size - 1)

/-- Bottom-up table lookup agrees with the full divide-and-conquer recursion,
including the exact split and the parenthesization selected on a tie. -/
theorem cell_correct (ds : Array Nat) {s n i : Nat} (hs : s < n) (hi : 0 < i)
    (hj : i+s < ds.size) : cell (dynamic (planStep ds) n) i s = direct ds i s := by
  induction s using Nat.strongRecOn generalizing i n with
  | ind s ih =>
    unfold cell
    rw [Array.getD_eq_getD_getElem? (i := s), dynamic_get _ hs, Option.getD_some,
        Array.getD_eq_getD_getElem?, planStep, Array.getElem?_ofFn, dif_pos (by omega),
        Option.getD_some, direct.eq_def]
    cases s with
    | zero => rfl
    | succ m =>
      apply best_congr
      intro k hk
      dsimp only
      rw [dif_pos hk, ih k (by omega) (by omega) hi (by omega),
        ih (m-k) (by omega) (by omega) (by omega) (by omega)]

/-- Costs of all parenthesizations. A leaf needs no scalar multiplications. -/
inductive Feasible (ds : Array Nat) : Nat → Nat → Nat → Prop
  | leaf (i : Nat) : Feasible ds i 0 0
  | split {i m k a b : Nat} (hk : k ≤ m) (l : Feasible ds i k a)
      (r : Feasible ds (i+k+1) (m-k) b) :
      Feasible ds i (m+1) (a + b + ds.getD (i-1) 0 * ds.getD (i+k) 0 * ds.getD (i+m+1) 0)

theorem direct_feasible (ds : Array Nat) (i s : Nat) :
    Feasible ds i s (direct ds i s).cost := by
  induction s using Nat.strongRecOn generalizing i with
  | ind s ih =>
    rw [direct.eq_def]
    cases s with
    | zero => exact .leaf i
    | succ m =>
      dsimp only
      generalize hf : (fun k : Nat => if _h : k ≤ m then
        combine ds i (i+k) (i+m+1) (direct ds i k) (direct ds (i+k+1) (m-k))
        else default) = f
      obtain ⟨k,hk,h⟩ := best_attained f m
      rw [h, ← hf]
      dsimp only
      rw [dif_pos hk]
      exact .split hk (ih k (by omega) i) (ih (m-k) (by omega) (i+k+1))

theorem direct_le {ds : Array Nat} {i s c : Nat} (hc : Feasible ds i s c) :
    (direct ds i s).cost ≤ c := by
  induction hc with
  | leaf i => rw [direct]; exact Nat.le_refl _
  | @split i m k a b hk _ _ hl hr =>
    rw [direct]
    apply Nat.le_trans (best_le _ hk)
    dsimp only
    rw [dif_pos hk]
    exact Nat.add_le_add_right (Nat.add_le_add hl hr) _

theorem plan_optimal (ds : Array Nat) {i s : Nat} (hi : 0 < i) (hj : i+s < ds.size) :
    let p := cell (planTable ds) i s
    Feasible ds i s p.cost ∧ ∀ c, Feasible ds i s c → p.cost ≤ c := by
  dsimp only [planTable]
  rw [cell_correct ds (by omega) hi hj]
  exact ⟨direct_feasible ds i s, fun _ => direct_le⟩

def matrixChain? (ds : Array Nat) : Option Plan :=
  if ds.size < 2 then none else some (cell (planTable ds) 1 (ds.size - 2))

def matrixChainDC? (ds : Array Nat) : Option Plan :=
  if ds.size < 2 then none else some (direct ds 1 (ds.size - 2))

theorem matrixChain_agree (ds : Array Nat) : matrixChain? ds = matrixChainDC? ds := by
  unfold matrixChain? matrixChainDC? planTable
  split
  · rfl
  · rw [cell_correct ds (by omega) (by omega) (by omega)]

def matrixEntries (ds : Array Nat) : List ((Nat × Nat) × (Nat × Nat)) :=
  let t := planTable ds
  (List.range' 1 (ds.size-1)).flatMap fun i =>
    (List.range (ds.size-i)).map fun s =>
      let p := cell t i s
      ((i,i+s),(p.cost,p.split))

/-! ## 4. Floyd–Warshall with explicit paths and unreachable pairs -/

structure Route where
  cost : Nat
  vertices : List Nat
  deriving DecidableEq, BEq, Repr

abbrev Weights := Array (Array (Option Nat))
abbrev Routes := Array (Array (Option Route))

/-- Vertices are numbered from 1. A missing edge is represented by none. -/
def weight (g : Weights) (i j : Nat) : Option Nat :=
  if 0 < i ∧ i ≤ g.size ∧ 0 < j ∧ j ≤ g.size then
    if i = j then some 0 else (g.getD (i-1) #[])[j-1]?.join
  else none

def atRoute (t : Routes) (i j : Nat) : Option Route :=
  (t.getD i #[]).getD j none

def grid (n : Nat) (f : Nat → Nat → Option Route) : Routes :=
  Array.ofFn fun i : Fin (n+1) => Array.ofFn fun j : Fin (n+1) => f i j

theorem at_grid (n : Nat) (f : Nat → Nat → Option Route) {i j : Nat}
    (hi : i ≤ n) (hj : j ≤ n) : atRoute (grid n f) i j = f i j := by
  simp only [atRoute, grid, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn,
    dif_pos (Nat.lt_succ_of_le hi), dif_pos (Nat.lt_succ_of_le hj), Option.getD_some]

/-- On equal cost keep the first candidate. -/
def choose : Option Route → Option Route → Option Route
  | none, b => b
  | a, none => a
  | some a, some b => if a.cost ≤ b.cost then some a else some b

theorem choose_le_left (a : Route) (b : Option Route) :
    ∃ c, choose (some a) b = some c ∧ c.cost ≤ a.cost := by
  cases b with
  | none => exact ⟨a,rfl,Nat.le_refl _⟩
  | some b =>
    rw [choose]
    split
    · exact ⟨a,rfl,Nat.le_refl _⟩
    · exact ⟨b,rfl,by omega⟩

theorem choose_le_right (a : Option Route) (b : Route) :
    ∃ c, choose a (some b) = some c ∧ c.cost ≤ b.cost := by
  cases a with
  | none => exact ⟨b,rfl,Nat.le_refl _⟩
  | some a =>
    rw [choose]
    split
    · exact ⟨a,rfl,by omega⟩
    · exact ⟨b,rfl,Nat.le_refl _⟩

def joinRoutes (a b : Route) : Route :=
  ⟨a.cost+b.cost, a.vertices ++ b.vertices.drop 1⟩

def via (t : Routes) (i j k : Nat) : Option Route := do
  return joinRoutes (← atRoute t i k) (← atRoute t k j)

def floydStage (g : Weights) : Nat → Routes
  | 0 => grid g.size fun i j =>
    (weight g i j).map fun w => ⟨w, if i = j then [i] else [i,j]⟩
  | k+1 =>
    let t := floydStage g k
    grid g.size fun i j => choose (atRoute t i j) (via t i j (k+1))

def floyd (g : Weights) : Routes := floydStage g g.size

def upperTriangle (g : Weights) : List ((Nat × Nat) × Option Route) :=
  let t := floyd g
  (List.range' 1 g.size).flatMap fun i =>
    (List.range' (i+1) (g.size-i)).map fun j => ((i,j), atRoute t i j)

/-- Paths permitted by the first k intermediate vertices.
Each step either keeps an earlier path or joins two earlier paths at k+1. -/
inductive Allowed (g : Weights) : Nat → Nat → Nat → Route → Prop
  | edge {i j w : Nat} (h : weight g i j = some w) :
    Allowed g 0 i j ⟨w, if i = j then [i] else [i,j]⟩
  | keep {k i j : Nat} {a : Route} (h : Allowed g k i j a) : Allowed g (k+1) i j a
  | join {k i j : Nat} {a b : Route} (h : Allowed g k i (k+1) a)
      (h' : Allowed g k (k+1) j b) : Allowed g (k+1) i j (joinRoutes a b)

theorem floyd_sound (g : Weights) {i j k : Nat} (hi : i ≤ g.size)
    (hj : j ≤ g.size) (hk : k ≤ g.size) {r : Route}
    (h : atRoute (floydStage g k) i j = some r) : Allowed g k i j r := by
  induction k generalizing i j r with
  | zero =>
    rw [floydStage, at_grid _ _ hi hj] at h
    cases hw : weight g i j with
    | none => rw [hw] at h; contradiction
    | some w =>
      rw [hw, Option.map_some, Option.some.injEq] at h
      subst r
      exact .edge hw
  | succ k ih =>
    rw [floydStage, at_grid _ _ hi hj] at h
    have old : atRoute (floydStage g k) i j = some r ∨ via (floydStage g k) i j (k+1) = some r := by
      generalize atRoute (floydStage g k) i j = a at *
      generalize via (floydStage g k) i j (k+1) = b at *
      cases a <;> cases b <;> simp only [choose] at h
      all_goals first | exact .inl h | exact .inr h | split at h <;> first | exact .inl h | exact .inr h
    rcases old with old | joined
    · exact .keep (ih hi hj (by omega) old)
    · simp only [via, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at joined
      obtain ⟨a,ha,b,hb,eq⟩ := joined
      subst r
      exact .join (ih hi hk (by omega) ha) (ih hk hj (by omega) hb)

theorem floyd_minimal (g : Weights) {i j k : Nat} {r : Route}
    (p : Allowed g k i j r) (hi : i ≤ g.size) (hj : j ≤ g.size) (hk : k ≤ g.size) :
    ∃ a, atRoute (floydStage g k) i j = some a ∧ a.cost ≤ r.cost := by
  induction p with
  | edge h =>
    rw [floydStage, at_grid _ _ hi hj, h]
    exact ⟨_,rfl,Nat.le_refl _⟩
  | keep _ ih =>
    obtain ⟨a,ha,le⟩ := ih hi hj (by omega)
    rw [floydStage, at_grid _ _ hi hj, ha]
    obtain ⟨c,hc,hle⟩ := choose_le_left a (via _ _ _ _)
    exact ⟨c,hc,Nat.le_trans hle le⟩
  | @join k i j a b _ _ ih ih' =>
    obtain ⟨u,hu,le⟩ := ih hi hk (by omega)
    obtain ⟨v,hv,le'⟩ := ih' hk hj (by omega)
    rw [floydStage, at_grid _ _ hi hj, via, hu, hv]
    obtain ⟨c,hc,hle⟩ := choose_le_right (atRoute (floydStage g k) i j) (joinRoutes u v)
    exact ⟨c,hc,Nat.le_trans hle (Nat.add_le_add le le')⟩

/-! ## 5. Held–Karp tours with arbitrary-precision bit sets -/
namespace Mask

abbrev Set := Nat
def empty : Set := 0
def isEmpty (s : Set) := s == 0
def full (n : Nat) : Set := (2^n - 1) <<< 1
def insert (i : Nat) (s : Set) : Set := s ||| 2^i
def erase (i : Nat) (s : Set) : Set := if s.testBit i then s ^^^ 2^i else s
def members (s : Set) : List Nat := (List.range (s.log2+1)).filter (s.testBit ·)

theorem mem_iff (i s : Nat) : i ∈ members s ↔ s.testBit i = true := by
  simp only [members, List.mem_filter, List.mem_range]
  refine ⟨And.right, fun h => ⟨?_,h⟩⟩
  apply Nat.lt_of_not_ge
  intro hi
  have := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.lt_log2_self (n := s))
    (Nat.pow_le_pow_right (by decide : 0 < 2) hi))
  rw [h] at this
  contradiction

theorem mem_full (i n : Nat) : i ∈ members (full n) ↔ 1 ≤ i ∧ i ≤ n := by
  simp only [mem_iff, full, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one,
    Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem mem_insert (i j s : Nat) : j ∈ members (insert i s) ↔ j ∈ members s ∨ i = j := by
  simp only [mem_iff, insert, Nat.testBit_or, Nat.testBit_two_pow,
    Bool.or_eq_true, decide_eq_true_eq]

theorem mem_erase (i j s : Nat) : j ∈ members (erase i s) ↔ j ∈ members s ∧ i ≠ j := by
  simp only [mem_iff, erase]
  by_cases e : i = j
  · subst j
    cases h : s.testBit i <;> simp [h]
  · split <;> simp [e]

theorem erase_lt {i s : Nat} (h : i ∈ members s) : erase i s < s := by
  apply Nat.lt_of_le_of_ne
  · apply Nat.le_of_testBit
    intro j hj
    exact (mem_iff _ _).mp ((mem_erase _ _ _).mp ((mem_iff _ _).mpr hj)).1
  · intro he
    have hh : i ∈ members (erase i s) := he.symm ▸ h
    exact ((mem_erase _ _ _).mp hh).2 rfl

end Mask

def cheapest (f : Nat → Option Route) (xs : List Nat) : Option Route :=
  xs.foldr (fun j result => choose (f j) result) none

theorem cheapest_mem (f : Nat → Option Route) (xs : List Nat) (r : Route)
    (h : cheapest f xs = some r) : ∃ j ∈ xs, f j = some r := by
  induction xs with
  | nil => contradiction
  | cons j xs ih =>
    change choose (f j) (cheapest f xs) = some r at h
    have splitChoice : f j = some r ∨ cheapest f xs = some r := by
      generalize f j = a at h ⊢
      generalize cheapest f xs = b at h ⊢
      cases a <;> cases b <;> simp only [choose] at h
      all_goals first | exact .inl h | exact .inr h | split at h <;> first | exact .inl h | exact .inr h
    rcases splitChoice with he | he
    · exact ⟨j,.head _,he⟩
    · obtain ⟨k,hk,hf⟩ := ih he
      exact ⟨k,.tail _ hk,hf⟩

theorem cheapest_le (f : Nat → Option Route) {xs : List Nat} {j : Nat} {r : Route}
    (hj : j ∈ xs) (hr : f j = some r) :
    ∃ c, cheapest f xs = some c ∧ c.cost ≤ r.cost := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    change ∃ c, choose (f x) (cheapest f xs) = some c ∧ _
    rcases List.mem_cons.mp hj with he | he
    · subst j; rw [hr]; exact choose_le_left _ _
    · obtain ⟨a,ha,le⟩ := ih he
      rw [ha]
      obtain ⟨c,hc,hle⟩ := choose_le_right (f x) a
      exact ⟨c,hc,Nat.le_trans hle le⟩

def extend (g : Weights) (t : Routes) (s i j : Nat) : Option Route := do
  let w ← weight g i j
  let rest ← atRoute t (Mask.erase j s) j
  return ⟨w+rest.cost, i :: rest.vertices⟩

def tourStep (g : Weights) (t : Routes) (s : Nat) : Array (Option Route) :=
  Array.ofFn fun i : Fin (g.size+1) =>
    if s = 0 then (weight g i g.size).map (fun w => ⟨w,[i.val,g.size]⟩)
    else cheapest (extend g t s i) (Mask.members s)

def tourTable (g : Weights) (s : Nat) := dynamic (tourStep g) (s+1)
def salesman (g : Weights) : Option Route :=
  let s := Mask.full (g.size-1)
  atRoute (tourTable g s) s g.size

/-- Each step visits a remaining vertex, clears it, and continues. With no
remaining vertices the only possible move is back to the last vertex. -/
inductive Tour (g : Weights) : Nat → Nat → Route → Prop
  | finish {i w : Nat} (edge : weight g i g.size = some w) :
    Tour g 0 i ⟨w,[i,g.size]⟩
  | step {s i j w : Nat} {r : Route} (mem : j ∈ Mask.members s)
      (edge : weight g i j = some w) (rest : Tour g (Mask.erase j s) j r) :
      Tour g s i ⟨w+r.cost,i :: r.vertices⟩

theorem weight_bounds {g : Weights} {i j w : Nat} (h : weight g i j = some w) :
    0 < i ∧ i ≤ g.size ∧ 0 < j ∧ j ≤ g.size := by
  unfold weight at h
  split at h
  · assumption
  · contradiction

theorem tour_eq (g : Weights) {s n i : Nat} (hs : s < n) (hi : i ≤ g.size) :
    atRoute (dynamic (tourStep g) n) s i =
    if s = 0 then (weight g i g.size).map (fun w => Route.mk w [i,g.size])
    else cheapest (extend g (dynamic (tourStep g) s) s i) (Mask.members s) := by
  unfold atRoute
  rw [Array.getD_eq_getD_getElem? (i := s), dynamic_get _ hs, Option.getD_some,
    Array.getD_eq_getD_getElem?, tourStep, Array.getElem?_ofFn, dif_pos (by omega)]
  rfl

theorem tour_sound (g : Weights) {s n i : Nat} (hs : s < n) (hi : i ≤ g.size)
    {r : Route} (h : atRoute (dynamic (tourStep g) n) s i = some r) : Tour g s i r := by
  induction s using Nat.strongRecOn generalizing n i r with
  | ind s ih =>
    rw [tour_eq g hs hi] at h
    split at h
    · next hz =>
      subst s
      obtain ⟨w,hw,eq⟩ := Option.map_eq_some_iff.mp h
      subst r
      exact .finish hw
    · obtain ⟨j,hj,hf⟩ := cheapest_mem _ _ _ h
      simp only [extend, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hf
      obtain ⟨w,hw,b,hb,eq⟩ := hf
      subst r
      exact .step hj hw (ih _ (Mask.erase_lt hj) (Mask.erase_lt hj) (weight_bounds hw).2.2.2 hb)

theorem tour_minimal (g : Weights) {s n i : Nat} {r : Route}
    (p : Tour g s i r) (hs : s < n) (hi : i ≤ g.size) :
    ∃ a, atRoute (dynamic (tourStep g) n) s i = some a ∧ a.cost ≤ r.cost := by
  induction p generalizing n with
  | finish edge =>
    rw [tour_eq g hs hi, if_pos rfl, edge]
    exact ⟨_,rfl,Nat.le_refl _⟩
  | @step s i j w r mem edge _ ih =>
    have lt := Mask.erase_lt mem
    obtain ⟨b,hb,le⟩ := ih lt (weight_bounds edge).2.2.2
    have hn : s ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt lt)
    rw [tour_eq g hs hi, if_neg hn]
    have he : extend g (dynamic (tourStep g) s) s i j = some ⟨w+b.cost,i::b.vertices⟩ := by
      simp [extend, edge, hb]
    obtain ⟨a,ha,hle⟩ := cheapest_le _ mem he
    exact ⟨a,ha,Nat.le_trans hle (Nat.add_le_add_left le w)⟩

theorem salesman_optimal (g : Weights) {r : Route} (h : salesman g = some r) :
    Tour g (Mask.full (g.size-1)) g.size r ∧
    ∀ q, Tour g (Mask.full (g.size-1)) g.size q → r.cost ≤ q.cost := by
  refine ⟨tour_sound g (Nat.lt_succ_self _) (Nat.le_refl _) h, ?_⟩
  intro q hq
  obtain ⟨a,ha,le⟩ := tour_minimal g hq (Nat.lt_succ_self _) (Nat.le_refl _)
  have he : some r = some a := h.symm.trans ha
  exact Option.some.inj he ▸ le

end Topic24
