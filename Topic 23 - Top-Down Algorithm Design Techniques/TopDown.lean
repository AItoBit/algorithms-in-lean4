import Std

/-!
# Topic 23 · Top-down algorithm design

From José A. Alonso Jiménez's notes on functional programming.
https://jaalonso.github.io/materias/PFconHaskell/temas/tema-23.html

The divide-and-conquer plan carries its termination argument. Search uses
explicit bounds so even cyclic or unsolvable inputs have a defined result.
-/

set_option autoImplicit false

namespace Topic23

universe u v
variable {P : Type u} {S : Type v} {α : Type u}

/-! ## 1. Divide and conquer -/

structure Plan (P : Type u) (S : Type v) where
  indivisible : P → Bool
  solve : P → S
  divide : P → List P
  combine : P → List S → S
  rank : P → Nat
  smaller : ∀ p, indivisible p = false → ∀ q ∈ divide p, rank q < rank p

def divideConquer (d : Plan P S) (p : P) : S :=
  if _h : d.indivisible p then d.solve p
  else d.combine p ((d.divide p).map (fun q => divideConquer d q))
termination_by d.rank p
decreasing_by
  exact d.smaller p (Bool.eq_false_iff.mpr _h) _ (by assumption)

namespace Sorting

variable [LE α] [DecidableLE α]

def leB (a b : α) : Bool := decide (a ≤ b)

def merge (xs ys : List α) : List α := xs.merge ys leB

def mergePlan : Plan (List α) (List α) where
  indivisible xs := decide (xs.length ≤ 1)
  solve := id
  divide xs := [xs.take (xs.length / 2), xs.drop (xs.length / 2)]
  combine xs := fun
    | [l,r] => merge l r
    | _ => xs
  rank := List.length
  smaller xs h ys hy := by
    simp at h hy
    rcases hy with rfl | rfl <;> simp only [List.length_take, List.length_drop] <;> omega

def mergeSort (xs : List α) : List α := divideConquer mergePlan xs

def quickPlan : Plan (List α) (List α) where
  indivisible xs := decide (xs.length ≤ 1)
  solve := id
  divide
    | [] => []
    | x :: xs => [xs.filter (fun y => leB y x), xs.filter (fun y => !leB y x)]
  combine
    | x :: _, [l,r] => l ++ x :: r
    | xs, _ => xs
  rank := List.length
  smaller xs _ ys hy := by
    cases xs with
    | nil => contradiction
    | cons x xs =>
      simp at hy
      rcases hy with rfl | rfl <;>
        exact Nat.lt_succ_of_le (List.length_filter_le _ xs)

def quickSort (xs : List α) : List α := divideConquer quickPlan xs

theorem mergeSort_split (xs : List α) (h : 1 < xs.length) :
    mergeSort xs = merge (mergeSort (xs.take (xs.length / 2)))
      (mergeSort (xs.drop (xs.length / 2))) := by
  unfold mergeSort
  rw [divideConquer]
  simp [mergePlan, Nat.not_le.mpr h]

theorem quickSort_split (x : α) (xs : List α) (h : 0 < xs.length) :
    quickSort (x :: xs) =
      quickSort (xs.filter fun y => leB y x) ++ x :: quickSort (xs.filter fun y => !leB y x) := by
  unfold quickSort
  rw [divideConquer]
  simp [quickPlan, Nat.ne_of_gt h]

/-- The output is ordered and preserves multiplicities. -/
def Correct (xs ys : List α) : Prop := ys.Perm xs ∧ ys.Pairwise (· ≤ ·)

variable [Std.IsLinearOrder α]

theorem merge_correct {l r a b : List α} (hl : Correct l a) (hr : Correct r b) :
    Correct (l ++ r) (merge a b) := by
  refine ⟨(List.merge_perm_append leB).trans (hl.1.append hr.1), ?_⟩
  have tr : ∀ a b c : α, leB a b → leB b c → leB a c := by
    simp only [leB, decide_eq_true_eq]
    exact fun _ _ _ hab hbc => Std.le_trans hab hbc
  have tot : ∀ a b : α, (leB a b || leB b a) = true := by
    simp only [Bool.or_eq_true, leB, decide_eq_true_eq]
    exact fun _ _ => Std.le_total
  simpa [leB, merge] using List.sorted_merge tr tot a b
    (by simpa [leB] using hl.2) (by simpa [leB] using hr.2)

theorem mergeSort_correct (xs : List α) : Correct xs (mergeSort xs) := by
  by_cases h : 1 < xs.length
  · rw [mergeSort_split xs h]
    have aux := merge_correct (mergeSort_correct (xs.take (xs.length / 2)))
      (mergeSort_correct (xs.drop (xs.length / 2)))
    rw [List.take_append_drop] at aux
    exact aux
  · have eq : mergeSort xs = xs := by
      unfold mergeSort
      rw [divideConquer]
      simp [mergePlan, Nat.le_of_not_gt h]
    rw [eq]
    refine ⟨.refl _, ?_⟩
    match xs with
    | [] | [_] => simp
    | _ :: _ :: _ => simp at h
termination_by xs.length
decreasing_by all_goals simp only [List.length_take, List.length_drop]; omega

theorem quickSort_correct (xs : List α) : Correct xs (quickSort xs) := by
  match xs with
  | [] | [_] =>
    unfold quickSort
    rw [divideConquer]
    simp [quickPlan, Correct]
  | x :: y :: ys =>
    let tail := y :: ys
    have hl := quickSort_correct (tail.filter fun z => leB z x)
    have hr := quickSort_correct (tail.filter fun z => !leB z x)
    rw [quickSort_split x tail (by simp [tail])]
    refine ⟨List.perm_middle.trans ((hl.1.append hr.1).trans
      (List.filter_append_perm (fun z => leB z x) tail) |>.cons x), ?_⟩
    have left : ∀ a ∈ quickSort (tail.filter fun z => leB z x), a ≤ x := by
      intro a ha
      exact of_decide_eq_true (List.mem_filter.mp (hl.1.mem_iff.mp ha)).2
    have right : ∀ b ∈ quickSort (tail.filter fun z => !leB z x), x ≤ b := by
      intro b hb
      have h := (List.mem_filter.mp (hr.1.mem_iff.mp hb)).2
      simp [leB] at h
      exact Std.le_of_not_ge h
    refine List.pairwise_append.mpr ⟨hl.2, List.pairwise_cons.mpr ⟨right, hr.2⟩, ?_⟩
    intro a ha b hb
    rcases List.mem_cons.mp hb with rfl | h
    · exact left a ha
    · exact Std.le_trans (left a ha) (right b h)
termination_by xs.length
decreasing_by all_goals exact Nat.lt_succ_of_le (List.length_filter_le _ _)

end Sorting

/-! ## 2. Depth-first state-space search

The recursive traversal visits successors in the same order as pushing them
onto a stack by a right fold. A depth of zero still inspects the current node.
-/

namespace Search

abbrev Step (α : Type u) := α → List α

def dfs (next : Step α) (goal : α → Bool) : Nat → α → List α
  | 0, x => if goal x then [x] else []
  | d + 1, x => if goal x then [x] else (next x).flatMap (dfs next goal d)

variable {next : Step α} {goal : α → Bool} {x y : α}

/-- Exactly the paths of at most d edges that stop at their first goal. -/
inductive Hit (next : Step α) (goal : α → Bool) : Nat → α → α → Prop where
  | done {d x} (hg : goal x = true) : Hit next goal d x x
  | step {d x y z} (hg : goal x = false) (hy : y ∈ next x)
      (hz : Hit next goal d y z) : Hit next goal (d+1) x z

theorem mem_dfs_iff {d : Nat} : y ∈ dfs next goal d x ↔ Hit next goal d x y := by
  constructor
  · intro h
    induction d generalizing x with
    | zero =>
      rw [dfs] at h
      split at h
      · obtain rfl := List.mem_singleton.mp h
        exact .done (by assumption)
      · contradiction
    | succ d ih =>
      rw [dfs] at h
      split at h
      · obtain rfl := List.mem_singleton.mp h
        exact .done (by assumption)
      · obtain ⟨z, hz, hy⟩ := List.mem_flatMap.mp h
        exact .step (by simp_all) hz (ih hy)
  · intro h
    induction h with
    | @done d x hg => cases d <;> simp [dfs, hg]
    | step hg hy _ ih =>
      rw [dfs, if_neg (by simp [hg])]
      exact List.mem_flatMap.mpr ⟨_, hy, ih⟩

theorem dfs_sound {d : Nat} (h : y ∈ dfs next goal d x) : goal y = true := by
  replace h := mem_dfs_iff.mp h
  induction h with
  | done hg => exact hg
  | step _ _ _ ih => exact ih

theorem dfs_invariant (P : α → Prop) (preserve : ∀ a, P a → ∀ b ∈ next a, P b)
    {d : Nat} (hx : P x) (h : y ∈ dfs next goal d x) : P y := by
  replace h := mem_dfs_iff.mp h
  induction h with
  | done => exact hx
  | step _ hy _ ih => exact ih (preserve _ hx _ hy)

end Search

namespace Queens

abbrev Position := Nat × Nat
abbrev Board := List Position

/-- Subtraction-free diagonal checks avoid truncated natural differences. -/
def compatible (a b : Position) : Bool :=
  a.1 != b.1 && a.2 != b.2 && a.1 + a.2 != b.1 + b.2 && a.1 + b.2 != b.1 + a.2

def valid (board : Board) (p : Position) : Bool := board.all (fun q => compatible q p)

structure Node where
  column : Nat
  size : Nat
  board : Board
  deriving Repr, DecidableEq

def next (s : Node) : List Node :=
  if s.column > s.size then [] else
  ((List.range' 1 s.size).filter (fun r => valid s.board (s.column, r))).map fun r =>
    ⟨s.column+1, s.size, s.board ++ [(s.column,r)]⟩

def goal (s : Node) : Bool := decide (s.size < s.column)
def solutions (n : Nat) : List Board := (Search.dfs next goal n ⟨1,n,[]⟩).map Node.board
def first? (n : Nat) : Option Board := (solutions n).head?
def count (n : Nat) : Nat := (solutions n).length

def Invariant (n : Nat) (s : Node) : Prop :=
  s.size = n ∧ s.column = s.board.length + 1 ∧ s.board.length ≤ n ∧
  s.board.Pairwise (fun a b => compatible a b = true) ∧
  ∀ p ∈ s.board, 1 ≤ p.1 ∧ p.1 ≤ n ∧ 1 ≤ p.2 ∧ p.2 ≤ n

theorem solution_correct {n : Nat} {b : Board} (hb : b ∈ solutions n) :
    b.length = n ∧ b.Pairwise (fun a c => compatible a c = true) ∧
      ∀ p ∈ b, 1 ≤ p.1 ∧ p.1 ≤ n ∧ 1 ≤ p.2 ∧ p.2 ≤ n := by
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hb
  have preserve : ∀ a, Invariant n a → ∀ c ∈ next a, Invariant n c := by
    intro a ha c hc
    unfold next at hc
    split at hc
    · contradiction
    rename_i hbound
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hc
    obtain ⟨hr, hv⟩ := List.mem_filter.mp hr
    obtain ⟨hsize, hcol, hlen, hp, hall⟩ := ha
    simp [List.mem_range', hsize] at hr
    have le : a.column ≤ n := by omega
    refine ⟨hsize, by simp [hcol], by simp; omega, ?_, ?_⟩
    · refine List.pairwise_append.mpr ⟨hp, by simp, ?_⟩
      intro p hq q hq'
      obtain rfl := List.mem_singleton.mp hq'
      exact List.all_eq_true.mp hv _ hq
    · intro p hq
      rcases List.mem_append.mp hq with h | h
      · exact hall p h
      · obtain rfl := List.mem_singleton.mp h
        simp; omega
  have h := Search.dfs_invariant (Invariant n) preserve (by simp [Invariant]) hs
  have hg := Search.dfs_sound hs
  obtain ⟨sz,col,len,pw,all⟩ := h
  simp only [goal, decide_eq_true_eq] at hg
  exact ⟨by omega, pw, all⟩

end Queens

namespace Knapsack

abbrev Item := Nat × Rat

structure Node where
  value : Rat
  weight : Nat
  capacity : Nat
  available : List Item
  chosen : List Item
  deriving Repr, DecidableEq

def compareItem (a b : Item) : Ordering :=
  (compare a.1 b.1).then (compareOfLessAndEq a.2 b.2)

def start (items : List Item) (capacity : Nat) : Node :=
  ⟨0, 0, capacity, items.mergeSort (fun a b => (compareItem a b).isLE), []⟩

/-- Keeping items of equal weight permits repeated use of the same item. -/
def next (s : Node) : List Node :=
  (s.available.filter (fun p => decide (s.weight + p.1 ≤ s.capacity))).map fun p =>
    ⟨s.value + p.2, s.weight + p.1, s.capacity,
      s.available.filter (fun q => decide (p.1 ≤ q.1)), p :: s.chosen⟩

def goal (s : Node) : Bool :=
  match s.available with
  | [] => true
  | p :: _ => decide (s.capacity < s.weight + p.1)

/-- Positive weights bound path length by capacity. Nonnegative values
allow the search to stop only at maximal packings. -/
def candidates (items : List Item) (capacity : Nat) : List Node :=
  if items.all (fun p => decide (0 < p.1 ∧ 0 ≤ p.2)) then
    Search.dfs next goal capacity (start items capacity)
  else []

/-- Use the full Haskell tuple order after comparing the objective values. -/
def choose (a b : Node) : Node :=
  if a.value < b.value then b
  else if a.value = b.value then
    let tie := (compare a.weight b.weight).then
      ((compare a.capacity b.capacity).then
        ((List.compareLex compareItem a.available b.available).then
          (List.compareLex compareItem a.chosen b.chosen)))
    if tie.isGT then a else b
  else a

def best? : List Node → Option Node
  | [] => none
  | a :: xs => some (xs.foldl choose a)

def solve? (items : List Item) (capacity : Nat) : Option (List Item × Rat) :=
  (best? (candidates items capacity)).map fun s => (s.chosen, s.value)

theorem choose_spec (a b : Node) :
    (choose a b = a ∨ choose a b = b) ∧
    a.value ≤ (choose a b).value ∧ b.value ≤ (choose a b).value := by
  unfold choose
  split
  · rename_i h
    exact ⟨Or.inr rfl, Std.le_of_lt h, Std.le_refl _⟩
  · rename_i h
    split
    · rename_i he
      dsimp
      split <;> simp [he, Std.le_refl]
    · exact ⟨Or.inl rfl, Std.le_refl _, Std.not_lt.mp h⟩

theorem fold_spec (xs : List Node) (a : Node) :
    xs.foldl choose a ∈ a :: xs ∧
    ∀ t ∈ a :: xs, t.value ≤ (xs.foldl choose a).value := by
  induction xs generalizing a with
  | nil => simp [Std.le_refl]
  | cons b xs ih =>
    rw [List.foldl_cons]
    obtain ⟨hm,hmax⟩ := ih (choose a b)
    obtain ⟨hab,ha,hb⟩ := choose_spec a b
    constructor
    · rcases List.mem_cons.mp hm with he | hmem
      · rw [he]; rcases hab with ha | hb <;> simp [*]
      · simp [hmem]
    · have hbound := hmax (choose a b) (List.mem_cons_self ..)
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact Std.le_trans ha hbound
      rcases List.mem_cons.mp ht with rfl | ht
      · exact Std.le_trans hb hbound
      · exact hmax _ (List.mem_cons_of_mem _ ht)

theorem best_spec {xs : List Node} {s : Node} (h : best? xs = some s) :
    s ∈ xs ∧ ∀ t ∈ xs, t.value ≤ s.value := by
  cases xs with
  | nil => contradiction
  | cons a xs =>
    obtain rfl := Option.some.inj h
    exact fold_spec xs a

def Invariant (items : List Item) (limit : Nat) (s : Node) : Prop :=
  s.capacity = limit ∧ s.weight ≤ limit ∧ s.weight = (s.chosen.map Prod.fst).sum ∧
  s.value = (s.chosen.map Prod.snd).sum ∧
  (∀ p ∈ s.available, p ∈ items) ∧ (∀ p ∈ s.chosen, p ∈ items)

theorem candidate_feasible {items : List Item} {limit : Nat} {s : Node}
    (h : s ∈ candidates items limit) : Invariant items limit s := by
  unfold candidates at h
  split at h
  · refine Search.dfs_invariant (Invariant items limit) ?_ ?_ h
    · intro a ha b hb
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hb
      obtain ⟨hp,hle⟩ := List.mem_filter.mp hp
      obtain ⟨hcap,_,hw,hv,avail,used⟩ := ha
      refine ⟨hcap, ?_, ?_, ?_, ?_, ?_⟩
      · exact hcap ▸ of_decide_eq_true hle
      · simp [hw, Nat.add_comm]
      · simp [hv, Rat.add_comm]
      · intro q hq; exact avail _ (List.mem_filter.mp hq).1
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact avail _ hp
        · exact used _ hq
    · simp [Invariant, start]
  · contradiction

/-- A returned packing is feasible and beats or ties every search candidate. -/
theorem solve_spec {items : List Item} {limit : Nat} {xs : List Item} {v : Rat}
    (h : solve? items limit = some (xs,v)) :
    (xs.map Prod.fst).sum ≤ limit ∧ (xs.map Prod.snd).sum = v ∧
    (∀ p ∈ xs, p ∈ items) ∧ (∀ t ∈ candidates items limit, t.value ≤ v) := by
  obtain ⟨s,hs,eq⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  obtain ⟨hc,hm⟩ := best_spec hs
  obtain ⟨_,hw,heq,hv,_,hall⟩ := candidate_feasible hc
  exact ⟨heq ▸ hw, hv.symm, hall, hm⟩

end Knapsack

/-! ## 3–4. Best-first search and hill climbing

The frontier is an ordered list. Best-first search keeps unexpanded nodes.
Hill climbing discards them at every step. Remaining work is exposed when
the expansion budget runs out.
-/

namespace Search

def insert (before : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if before x y then x :: y :: ys else y :: insert before x ys

def enqueue (before : α → α → Bool) (newNodes pending : List α) : List α :=
  newNodes.foldr (insert before) pending

structure Report (α : Type u) where
  solutions : List α
  pending : List α
  deriving Repr

def run (localOnly : Bool) (before : α → α → Bool) (next : Step α)
    (goal : α → Bool) : Nat → List α → Report α
  | 0, q => ⟨[], q⟩
  | _ + 1, [] => ⟨[], []⟩
  | fuel + 1, x :: xs =>
    if goal x then
      if localOnly then ⟨[x], []⟩ else
        let r := run localOnly before next goal fuel xs
        ⟨x :: r.solutions, r.pending⟩
    else
      run localOnly before next goal fuel
        (enqueue before (next x) (if localOnly then [] else xs))

def bestFirst (before : α → α → Bool) (next : Step α) (goal : α → Bool)
    (fuel : Nat) (x : α) := run false before next goal fuel [x]

def hillClimb (before : α → α → Bool) (next : Step α) (goal : α → Bool)
    (fuel : Nat) (x : α) := run true before next goal fuel [x]

theorem mem_insert {a b : α} {xs : List α} {before : α → α → Bool} :
    a ∈ insert before b xs ↔ a = b ∨ a ∈ xs := by
  induction xs with
  | nil => simp [insert]
  | cons y ys ih =>
    rw [insert]
    split <;> simp [ih, or_left_comm]

theorem mem_enqueue {a : α} {xs ys : List α} {before : α → α → Bool} :
    a ∈ enqueue before xs ys ↔ a ∈ xs ∨ a ∈ ys := by
  unfold enqueue
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.foldr_cons, mem_insert, ih, List.mem_cons, or_assoc]

section Priority

variable {β : Type v} [LE β] [LT β] [DecidableLT β] [Std.IsLinearOrder β]
  [Std.LawfulOrderLT β]

def cheaper (cost : α → β) (a b : α) : Bool := decide (cost a < cost b)

theorem insert_sorted (cost : α → β) (x : α) {xs : List α}
    (h : xs.Pairwise (fun a b => cost a ≤ cost b)) :
    (insert (cheaper cost) x xs).Pairwise (fun a b => cost a ≤ cost b) := by
  induction xs with
  | nil => simp [insert]
  | cons y ys ih =>
    obtain ⟨hhead,htail⟩ := List.pairwise_cons.mp h
    rw [insert]
    split
    · rename_i hxy
      have le : cost x ≤ cost y := Std.le_of_lt (of_decide_eq_true hxy)
      refine List.pairwise_cons.mpr ⟨?_, h⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact le
      · exact Std.le_trans le (hhead z hz)
    · rename_i hyx
      refine List.pairwise_cons.mpr ⟨?_, ih htail⟩
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact Std.not_lt.mp (fun hlt => hyx (decide_eq_true hlt))
      · exact hhead z hz

/-- The first item after extending a sorted frontier has minimum cost. -/
theorem enqueue_sorted (cost : α → β) (xs : List α) {q : List α}
    (h : q.Pairwise (fun a b => cost a ≤ cost b)) :
    (enqueue (cheaper cost) xs q).Pairwise (fun a b => cost a ≤ cost b) := by
  induction xs with
  | nil => exact h
  | cons x _ ih => exact insert_sorted cost x ih

end Priority

theorem run_sound {localOnly : Bool} {before : α → α → Bool}
    {next : Step α} {goal : α → Bool} {fuel : Nat} {q : List α} {y : α}
    (P : α → Prop) (preserve : ∀ a, P a → ∀ b ∈ next a, P b)
    (initial : ∀ x ∈ q, P x)
    (h : y ∈ (run localOnly before next goal fuel q).solutions) :
    goal y = true ∧ P y := by
  induction fuel generalizing q with
  | zero => simp [run] at h
  | succ fuel ih =>
    cases q with
    | nil => simp [run] at h
    | cons x xs =>
      have hx := initial x (by simp)
      have hxs : ∀ a ∈ xs, P a := fun a ha => initial _ (List.mem_cons_of_mem _ ha)
      rw [run] at h
      split at h
      · rename_i hg
        split at h
        · obtain rfl := List.mem_singleton.mp h
          exact ⟨hg,hx⟩
        · rcases List.mem_cons.mp h with rfl | hh
          · exact ⟨hg,hx⟩
          · exact ih hxs hh
      · refine ih ?_ h
        intro a ha
        rcases mem_enqueue.mp ha with hn | hp
        · exact preserve _ hx _ hn
        · split at hp
          · contradiction
          · exact hxs _ hp

end Search

namespace Puzzle

abbrev Position := Nat × Nat
/-- Tile i occupies board[i]. Tile zero is the blank. -/
abbrev Board := Array Position

def initial : Board := #[(2,2),(1,1),(1,3),(3,3),(3,2),(1,2),(2,3),(2,1),(3,1)]
def target : Board := #[(2,2),(1,3),(2,3),(3,3),(3,2),(3,1),(2,1),(1,1),(1,2)]

def distance (p q : Position) : Nat :=
  (p.1 - q.1) + (q.1 - p.1) + (p.2 - q.2) + (q.2 - p.2)

def adjacent (p q : Position) : Bool := distance p q == 1

def moves (b : Board) : List Board :=
  if b.size = 9 then
    ((List.range' 1 8).filter (fun i => adjacent (b.getD 0 (0,0)) (b.getD i (0,0)))).map
      (fun i => b.swapIfInBounds 0 i)
  else []

/-- The lecture heuristic counts all nine tiles, including the blank. -/
def heuristic (b : Board) : Nat :=
  ((List.range 9).map fun i => distance (b.getD i (0,0)) (target.getD i (0,0))).sum

structure Path where
  current : Board
  prior : List Board
  score : Nat
  deriving Repr

def start : Path := ⟨initial, [], heuristic initial⟩
def goal (p : Path) : Bool := p.current == target
def before : Path → Path → Bool := Search.cheaper Path.score

def next (p : Path) : List Path :=
  ((moves p.current).filter fun b => !p.prior.contains b).map fun b =>
    ⟨b, p.current :: p.prior, heuristic b⟩

def solve (budget : Nat) : Search.Report Path :=
  Search.bestFirst before next goal budget start

/-- A path starts at the given board and extends only by a legal slide. -/
inductive Legal : Path → Prop where
  | start : Legal Puzzle.start
  | slide {p : Path} {b : Board} (prev : Legal p)
      (move : b ∈ moves p.current) (fresh : b ∉ p.prior) :
      Legal ⟨b, p.current :: p.prior, heuristic b⟩

theorem solve_sound {budget : Nat} {p : Path} (h : p ∈ (solve budget).solutions) :
    p.current = target ∧ Legal p := by
  have preserve : ∀ a, Legal a → ∀ b ∈ next a, Legal b := by
    intro a ha b hb
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
    obtain ⟨hm,hf⟩ := List.mem_filter.mp hc
    exact .slide ha hm (by simpa using hf)
  have r := Search.run_sound Legal preserve (by simp [Legal.start]) h
  exact ⟨eq_of_beq r.1, r.2⟩

end Puzzle

namespace Coins

def denominations : List Nat := [1,2,5,10,20,50,100]
abbrev Node := Nat × List Nat

def next (s : Node) : List Node :=
  (denominations.filter (fun c => decide (c ≤ s.1))).map fun c => (s.1-c,c::s.2)

def goal (s : Node) : Bool := s.1 == 0

def run (n : Nat) : Search.Report Node :=
  Search.hillClimb (Search.cheaper (fun s : Node => s.1)) next goal (n+1) (n, [])

def change? (n : Nat) : Option (List Nat) := (run n).solutions.head?.map Prod.snd

theorem change_correct {n : Nat} {cs : List Nat} (h : change? n = some cs) :
    cs.sum = n ∧ ∀ c ∈ cs, c ∈ denominations := by
  obtain ⟨s,hs,rfl⟩ := Option.map_eq_some_iff.mp h
  have mem := List.mem_of_mem_head? hs
  let P := fun s : Node => s.1 + s.2.sum = n ∧ ∀ c ∈ s.2, c ∈ denominations
  have preserve : ∀ a, P a → ∀ b ∈ next a, P b := by
    intro a ha b hb
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
    obtain ⟨hcoin,hle⟩ := List.mem_filter.mp hc
    have le : c ≤ a.1 := of_decide_eq_true hle
    obtain ⟨ht,hd⟩ := ha
    refine ⟨?_, ?_⟩
    · simp [List.sum_cons]; omega
    · intro d hd'
      rcases List.mem_cons.mp hd' with rfl | hm
      · exact hcoin
      · exact hd d hm
  have r := Search.run_sound P preserve (by simp [P]) mem
  have hz : s.1 = 0 := eq_of_beq r.1
  exact ⟨by simpa [hz] using r.2.1, r.2.2⟩

end Coins

namespace Prim

abbrev Edge := Nat × Nat × Int

structure Graph where
  vertices : List Nat
  edges : List Edge
  deriving Repr

def exampleGraph : Graph :=
  ⟨[1,2,3,4,5], [(1,2,12),(1,3,34),(1,5,78),(2,4,55),(2,5,32),
    (3,4,61),(3,5,44),(4,5,93)]⟩

structure Node where
  cost : Int
  tree : List Nat
  remaining : List Nat
  chosen : List Edge
  deriving Repr, DecidableEq

/-- The example graph is directed. To represent an undirected edge, supply both arcs. -/
def next (g : Graph) (s : Node) : List Node :=
  s.tree.flatMap fun x => s.remaining.flatMap fun y =>
    (g.edges.find? (fun e => e.1 == x && e.2.1 == y)).toList.map fun e =>
      ⟨e.2.2, y :: s.tree, s.remaining.erase y, e :: s.chosen⟩

def goal (s : Node) : Bool := s.remaining.isEmpty

def compareEdge (a b : Edge) : Ordering :=
  (compare a.1 b.1).then ((compare a.2.1 b.2.1).then (compare a.2.2 b.2.2))

/-- Equal-cost arcs use the same lexicographic state order as the notes. -/
def before (a b : Node) : Bool :=
  ((compare a.cost b.cost).then
    ((compare a.tree b.tree).then
      ((compare a.remaining b.remaining).then
        (List.compareLex compareEdge a.chosen b.chosen)))).isLT

def run (g : Graph) (root : Nat) (rest : List Nat) : Search.Report Node :=
  Search.hillClimb before (next g) goal
    (rest.length+1) ⟨0,[root],rest,[]⟩

def tree? (g : Graph) : Option (List Edge) :=
  match g.vertices with
  | [] => some []
  | x :: xs => (run g x xs).solutions.head?.map Node.chosen

/-- Every successful nonempty run selects one input edge for each vertex
after the root. This statement does not assume undirected edges. -/
theorem tree_spec {g : Graph} {es : List Edge} (h : tree? g = some es) :
    es.length = g.vertices.length - 1 ∧ ∀ e ∈ es, e ∈ g.edges := by
  unfold tree? at h
  split at h
  · cases h; simp [*]
  · rename_i x xs he
    obtain ⟨s,hs,rfl⟩ := Option.map_eq_some_iff.mp h
    have mem := List.mem_of_mem_head? hs
    let P := fun s : Node => s.chosen.length + s.remaining.length = xs.length ∧
      ∀ e ∈ s.chosen, e ∈ g.edges
    have preserve : ∀ a, P a → ∀ b ∈ next g a, P b := by
      intro a ha b hb
      obtain ⟨u,_,hu⟩ := List.mem_flatMap.mp hb
      obtain ⟨v,hv,hv'⟩ := List.mem_flatMap.mp hu
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hv'
      obtain ⟨hlen,hall⟩ := ha
      refine ⟨?_, ?_⟩
      · have hp := List.length_pos_of_mem hv
        simp [List.length_erase_of_mem hv]; omega
      · intro f hf
        rcases List.mem_cons.mp hf with rfl | hm
        · exact List.mem_of_find?_eq_some (Option.mem_toList.mp he)
        · exact hall _ hm
    have r := Search.run_sound P preserve (by simp [P]) mem
    have hempty : s.remaining = [] := by simpa [goal] using r.1
    exact ⟨by simpa [he, hempty] using r.2.1, r.2.2⟩

end Prim
end Topic23
