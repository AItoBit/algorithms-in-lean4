import Init

/-!
# Topic 18 · The table abstract data type

Lean version of José A. Alonso Jiménez's lecture on tables.
https://jaalonso.github.io/materias/PFconHaskell/temas/tema-18.html

A missing lookup returns `none`. A bounded write outside the index range
leaves the table unchanged. An association list can contain repeated keys,
so lookups and updates target the first occurrence.
-/

set_option autoImplicit false

namespace Topic18

universe u v w
variable {K : Type u} {V : Type v} {W : Type w}

/-! ## 1.1. Inclusive ranges and zero-based indices -/

class Ix (K : Type u) where
  range : K × K → List K

namespace Ix

instance : Ix Nat where
  range p := List.range' p.1 (p.2 + 1 - p.1)

instance : Ix Int where
  range p := (List.range (p.2 - p.1 + 1).toNat).map (fun i => p.1 + Int.ofNat i)

instance : Ix Char where
  range p := ((range (p.1.toNat, p.2.toNat)).filter
    (fun n => decide (Nat.isValidChar n))).map Char.ofNat

instance : Ix Bool where
  range p := match p with
    | (false, true) => [false, true]
    | (true, false) => []
    | (b, _) => [b]

instance : Ix Ordering where
  range p := match p with
    | (.lt, .gt) => [.lt, .eq, .gt]
    | (.lt, .eq) => [.lt, .eq]
    | (.eq, .gt) => [.eq, .gt]
    | (a, b) => if a = b then [a] else []

instance [Ix K] [Ix V] : Ix (K × V) where
  range p := (range (p.1.1, p.2.1)).flatMap fun i =>
    (range (p.1.2, p.2.2)).map fun j => (i, j)

variable [Ix K]

def rangeSize (b : K × K) : Nat := (range b).length

variable [DecidableEq K]

def inRange (b : K × K) (i : K) : Bool := decide (i ∈ range b)

def index? (b : K × K) (i : K) : Option Nat :=
  if inRange b i then some ((range b).idxOf i) else none

omit [Ix K] in
theorem at_idxOf {xs : List K} {i : K} (h : i ∈ xs) :
    xs[xs.idxOf i]? = some i := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    by_cases ha : a = i
    · subst a; simp
    · simp [List.idxOf_cons, cond_eq_if, ha, ih (List.mem_cons.mp h |>.resolve_left (Ne.symm ha))]

theorem index_correct {b : K × K} {i : K} {n : Nat} (h : index? b i = some n) :
    (range b)[n]? = some i := by
  simp [index?, inRange] at h
  rw [← h.2]
  exact at_idxOf h.1

omit [Ix K] in
theorem idxOf_ne {xs : List K} {i j : K} (hi : i ∈ xs) (hne : i ≠ j) :
    xs.idxOf i ≠ xs.idxOf j := by
  intro eq
  have hj : j ∈ xs := List.idxOf_lt_length_iff.mp
    (eq ▸ List.idxOf_lt_length_of_mem hi)
  exact hne (Option.some.inj ((at_idxOf hi).symm.trans
    ((congrArg (fun n => xs[n]?) eq).trans (at_idxOf hj))))

end Ix

/-! ## 1.2. Immutable arrays with an optional value in each cell -/

structure BoundedArray (K : Type u) (V : Type v) [Ix K] where
  bounds : K × K
  cells : Array (Option V)
  size_eq : cells.size = (Ix.range bounds).length
  deriving Repr, DecidableEq

namespace BoundedArray

variable [Ix K]

def indices (t : BoundedArray K V) : List K := Ix.range t.bounds
def elems (t : BoundedArray K V) : List (Option V) := t.cells.toList
def assocs (t : BoundedArray K V) : List (K × Option V) := t.indices.zip t.elems

def tabulate (b : K × K) (f : K → Option V) : BoundedArray K V :=
  ⟨b, ((Ix.range b).map f).toArray, by simp⟩

/-- Extra values are ignored and missing values give uninitialized cells. -/
def listArray (b : K × K) (vs : List V) : BoundedArray K V :=
  ⟨b, ((List.range (Ix.rangeSize b)).map fun n => vs[n]?).toArray,
    by simp [Ix.rangeSize]⟩

variable [DecidableEq K]

/-- Range membership is independent of whether the cell has been initialized. -/
def hasIndex (t : BoundedArray K V) (i : K) : Bool := Ix.inRange t.bounds i

def lookup (t : BoundedArray K V) (i : K) : Option V :=
  t.cells[t.indices.idxOf i]?.join

/-- An absent key has offset equal to the array size. -/
def put (t : BoundedArray K V) (i : K) (v : V) : BoundedArray K V :=
  ⟨t.bounds, t.cells.setIfInBounds (t.indices.idxOf i) (some v),
    Array.size_setIfInBounds.trans t.size_eq⟩

/-- The batch operation rejects out-of-range keys. Later writes take precedence. -/
def update? (t : BoundedArray K V) (pairs : List (K × V)) : Option (BoundedArray K V) :=
  if pairs.all (fun p => t.hasIndex p.1) then
    some (pairs.foldl (fun r p => r.put p.1 p.2) t)
  else none

def array? (b : K × K) (pairs : List (K × V)) : Option (BoundedArray K V) :=
  (tabulate b (fun _ => none)).update? pairs

def accumArray? (f : V → W → V) (init : V) (b : K × K) (pairs : List (K × W)) :
    Option (BoundedArray K V) :=
  if pairs.all (fun p => Ix.inRange b p.1) then
    some (tabulate b fun i => some (pairs.foldl
      (fun z p => if p.1 = i then f z p.2 else z) init))
  else none

def histogram (b : K × K) (xs : List K) : BoundedArray K Nat :=
  tabulate b (fun i => some (xs.count i))

theorem lookup_tabulate (b : K × K) (f : K → Option V) (i : K) (h : i ∈ Ix.range b) :
    (tabulate b f).lookup i = f i := by
  simp [lookup, tabulate, indices, List.getElem?_map, Ix.at_idxOf h]

theorem histogram_count (b : K × K) (xs : List K) (i : K) (h : i ∈ Ix.range b) :
    (histogram b xs).lookup i = some (xs.count i) :=
  lookup_tabulate b (fun k => some (xs.count k)) i h

/-- Accumulate a unit weight for each in-range sample, as in §1.2.7. -/
def histogramViaAccum? (b : K × K) (xs : List K) : Option (BoundedArray K Nat) :=
  accumArray? (· + ·) 0 b ((xs.filter (Ix.inRange b)).map fun i => (i, 1))

omit [Ix K] in
theorem fold_count (xs : List K) (i : K) (n : Nat) :
    xs.foldl (fun z k => if k = i then z + 1 else z) n = n + xs.count i := by
  induction xs generalizing n with
  | nil => simp
  | cons k ks ih =>
    by_cases h : k = i
    · subst k; simp [ih, Nat.add_comm, Nat.add_left_comm]
    · simp [h, ih, List.count_cons_of_ne h]

theorem histogramViaAccum_count (b : K × K) (xs : List K) (i : K) (h : i ∈ Ix.range b) :
    (histogramViaAccum? b xs).bind (fun t => t.lookup i) = some (xs.count i) := by
  have hall : ((xs.filter (Ix.inRange b)).map fun k => (k, 1)).all
      (fun p => Ix.inRange b p.1) = true := by
    rw [List.all_eq_true]
    intro p hp
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp
    exact (List.mem_filter.mp hk).2
  have hi : Ix.inRange b i = true := decide_eq_true h
  unfold histogramViaAccum? accumArray?
  rw [if_pos hall, Option.bind_some, lookup_tabulate b _ i h]
  simp only [List.foldl_map, fold_count, Nat.zero_add, List.count_filter hi]

end BoundedArray

namespace Examples

def squares (n : Nat) : BoundedArray Nat Nat :=
  BoundedArray.tabulate (0, n) (fun i => some (i ^ 2))

def letters : Option (BoundedArray Nat Char) :=
  BoundedArray.array? (1, 4) [(3, 'c'), (2, 'a'), (1, 'f'), (4, 'e')]

def matrix : BoundedArray (Nat × Nat) Nat :=
  BoundedArray.tabulate ((1, 1), (2, 3)) (fun p => some (p.1 * p.2))

/-- Tabulate F₀ = F₁ = 1 up to and including index n. -/
def fibs (n : Nat) : BoundedArray Nat Nat :=
  let vals := (List.range (n + 1)).foldl (fun (vs : Array Nat) i =>
    vs.push (if i < 2 then 1 else vs.getD (i-1) 0 + vs.getD (i-2) 0)) #[]
  BoundedArray.listArray (0, n) vals.toList

end Examples

/-! ## 2. Table operations and laws

The comparison between tables observes lookups at every key, not storage order.
Only the bounded implementation restricts which keys are writable.
-/

structure TableOps (K : Type u) (V : Type v) (T : Type w) where
  fromList? : List (K × V) → Option T
  lookup : T → K → Option V
  put : T → K → V → T
  writable : T → K → Bool

variable {T : Type w}

def TableOps.Same (o : TableOps K V T) (s t : T) : Prop :=
  ∀ k, o.lookup s k = o.lookup t k

structure TableLaws (o : TableOps K V T) : Prop where
  overwrite (t : T) (i : K) (v w : V) :
    o.Same (o.put (o.put t i v) i w) (o.put t i w)
  commute (t : T) (i j : K) (v w : V) (hne : i ≠ j) :
    o.Same (o.put (o.put t i v) j w) (o.put (o.put t j w) i v)
  lookup_self (t : T) (i : K) (v : V) (h : o.writable t i = true) :
    o.lookup (o.put t i v) i = some v
  lookup_other (t : T) (i j : K) (v : V) (hne : i ≠ j) :
    o.lookup (o.put t i v) j = o.lookup t j

variable [DecidableEq K]

theorem TableOps.laws_of_lookup (o : TableOps K V T)
    (stable : ∀ t i v j, o.writable (o.put t i v) j = o.writable t j)
    (step : ∀ t i v j, o.lookup (o.put t i v) j =
      if i = j ∧ o.writable t i = true then some v else o.lookup t j) :
    TableLaws o where
  overwrite t i v w k := by
    simp only [step, stable]
    split <;> rfl
  commute t i j v w hne k := by
    simp only [step, stable]
    by_cases h : i = k
    · subst k; simp [Ne.symm hne]
    · simp [h]
  lookup_self t i v h := by simp [step, h]
  lookup_other t i j v h := by simp [step, h]

omit [DecidableEq K] in
/-- The fourth test in §4.3 first initializes the key being observed. -/
theorem TableLaws.lookup_preinitialized {o : TableOps K V T} (laws : TableLaws o)
    (t : T) (i j : K) (v w : V) (hne : i ≠ j) :
    o.lookup (o.put (o.put t j w) i v) j = o.lookup (o.put t j w) j :=
  laws.lookup_other _ _ _ _ hne

/-! ## 3.1. Tables as functions -/

structure FunctionTable (K : Type u) (V : Type v) where
  lookup : K → Option V

instance : CoeFun (FunctionTable K V) (fun _ => K → Option V) := ⟨FunctionTable.lookup⟩
instance : ToString (FunctionTable K V) := ⟨fun _ => "<<A table>>"⟩

namespace FunctionTable

def put (t : FunctionTable K V) (i : K) (v : V) : FunctionTable K V :=
  ⟨fun j => if i = j then some v else t j⟩

def fromList (pairs : List (K × V)) : FunctionTable K V :=
  pairs.foldr (fun p t => put t p.1 p.2) ⟨fun _ => none⟩

def ops : TableOps K V (FunctionTable K V) :=
  ⟨fun ps => some (fromList ps), fun t i => t i, put, fun _ _ => true⟩

theorem laws : TableLaws (ops (K := K) (V := V)) :=
  ops.laws_of_lookup (fun _ _ _ _ => rfl) (by intros; simp [ops, put])

end FunctionTable

/-! ## 3.2. Association lists -/

structure AssocTable (K : Type u) (V : Type v) where
  pairs : List (K × V)
  deriving Repr, DecidableEq

namespace AssocTable

def find (i : K) : List (K × V) → Option V
  | [] => none
  | (j, v) :: rest => if j = i then some v else find i rest

def lookup (t : AssocTable K V) (i : K) : Option V := find i t.pairs

def update (i : K) (v : V) : List (K × V) → List (K × V)
  | [] => [(i, v)]
  | (j, w) :: rest =>
    if j = i then (i, v) :: rest else (j, w) :: update i v rest

def put (t : AssocTable K V) (i : K) (v : V) : AssocTable K V :=
  ⟨update i v t.pairs⟩

theorem find_update (ps : List (K × V)) (i : K) (v : V) (j : K) :
    find j (update i v ps) = if i = j then some v else find j ps := by
  induction ps with
  | nil => simp [update, find]
  | cons p ps ih =>
    rcases p with ⟨k, w⟩
    by_cases hk : k = i
    · subst k; simp [update, find]; split <;> rfl
    · simp only [update, if_neg hk, find, ih]
      by_cases h : k = j
      · subst k; simp [Ne.symm hk]
      · simp [h]

theorem lookup_fromList (ps : List (K × V)) (i : K) :
    lookup ⟨ps⟩ i = FunctionTable.fromList ps i := by
  change find i ps = _
  unfold FunctionTable.fromList
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [find, List.foldr_cons, FunctionTable.put, ih]

def ops : TableOps K V (AssocTable K V) :=
  ⟨fun ps => some ⟨ps⟩, lookup, put, fun _ _ => true⟩

theorem laws : TableLaws (ops (K := K) (V := V)) :=
  ops.laws_of_lookup (fun _ _ _ _ => rfl) (by intros; simp [ops, lookup, put, find_update])

/-- Inserting at two distinct, absent keys may change the storage order. -/
theorem update_commute_perm (ps : List (K × V)) (i j : K) (v w : V) (h : i ≠ j) :
    (update j w (update i v ps)).Perm (update i v (update j w ps)) := by
  induction ps with
  | nil => simpa [update, h, Ne.symm h] using List.Perm.swap (j,w) (i,v) []
  | cons p ps ih =>
    rcases p with ⟨k, u⟩
    by_cases hi : k = i
    · subst k; simp [update, h]
    by_cases hj : k = j
    · subst k; simp [update, Ne.symm h]
    simp only [update, if_neg hi, if_neg hj]
    exact ih.cons _

theorem update_overwrite (ps : List (K × V)) (i : K) (v w : V) :
    update i w (update i v ps) = update i w ps := by
  induction ps with
  | nil => simp [update]
  | cons p ps ih =>
    rcases p with ⟨k,u⟩
    by_cases h : k = i <;> simp [update, h, ih]

/-- The nonempty, consecutive-key input used in the property tests. -/
def generated (first : V) (rest : List V) : AssocTable Nat V :=
  ⟨(List.range' 1 (rest.length + 1)).zip (first :: rest)⟩

def UniqueKeys (ps : List (K × V)) : Prop := (ps.map Prod.fst).Nodup

theorem generated_unique (v : V) (vs : List V) : UniqueKeys (generated v vs).pairs := by
  unfold UniqueKeys generated
  rw [List.map_fst_zip (by simp)]
  exact List.nodup_range'

theorem update_keys (ps : List (K × V)) (i : K) (v : V) :
    (update i v ps).map Prod.fst =
      if i ∈ ps.map Prod.fst then ps.map Prod.fst else ps.map Prod.fst ++ [i] := by
  induction ps with
  | nil => simp [update]
  | cons p ps ih =>
    rcases p with ⟨k,w⟩
    by_cases h : k = i
    · subst k; simp [update]
    · have he : i ∈ k :: ps.map Prod.fst ↔ i ∈ ps.map Prod.fst := by
        rw [List.mem_cons, or_iff_right (Ne.symm h)]
      simp only [update, if_neg h, List.map_cons, ih, he, List.cons_append]
      split <;> rfl

theorem update_unique {ps : List (K × V)} (h : UniqueKeys ps) (i : K) (v : V) :
    UniqueKeys (update i v ps) := by
  unfold UniqueKeys at *
  rw [update_keys]
  split
  · exact h
  · apply List.perm_append_comm.nodup
    exact List.nodup_cons.mpr ⟨by assumption, h⟩

/-- Literal pair-removal test from §3.2. It is not reflexive on repeated
identical pairs, so it is kept separate from Lean's structural equality. -/
def samePairs [DecidableEq V] : List (K × V) → List (K × V) → Bool
  | [], ys => ys.isEmpty
  | p :: xs, ys => decide (p ∈ ys) && samePairs xs (ys.filter (· != p))

theorem samePairs_iff_perm [DecidableEq V] (xs ys : List (K × V)) (h : ys.Nodup) :
    samePairs xs ys = true ↔ xs.Perm ys := by
  induction xs generalizing ys with
  | nil => simp [samePairs]
  | cons p xs ih =>
    rw [samePairs, Bool.and_eq_true, decide_eq_true_eq, ← h.erase_eq_filter p,
      ih _ (h.erase p), List.cons_perm_iff_perm_erase]

omit [DecidableEq K] in
theorem UniqueKeys.nodup {ps : List (K × V)} (h : UniqueKeys ps) : ps.Nodup :=
  List.Pairwise.of_map Prod.fst (fun _ _ hne eq => hne (congrArg Prod.fst eq)) h

theorem samePairs_commute [DecidableEq V] (ps : List (K × V)) (h : UniqueKeys ps)
    (i j : K) (v w : V) (hne : i ≠ j) :
    samePairs (update j w (update i v ps)) (update i v (update j w ps)) = true :=
  (samePairs_iff_perm _ _ (update_unique (update_unique h j w) i v).nodup).mpr
    (update_commute_perm ps i j v w hne)

theorem samePairs_overwrite [DecidableEq V] (ps : List (K × V)) (h : UniqueKeys ps)
    (i : K) (v w : V) :
    samePairs (update i w (update i v ps)) (update i w ps) = true := by
  rw [update_overwrite, samePairs_iff_perm _ _ (update_unique h i w).nodup]

end AssocTable

/-! ## 3.3. Tables as bounded arrays -/

namespace BoundedArray

variable [Ix K]

/-- A nonempty list determines the minimum and maximum indices.
An empty input has no bounds. -/
def fromList? [Min K] [Max K] (ps : List (K × V)) : Option (BoundedArray K V) :=
  let keys := ps.map Prod.fst
  match keys.min?, keys.max? with
  | some lo, some hi => array? (lo, hi) ps
  | _, _ => none

theorem put_outside (t : BoundedArray K V) (i : K) (v : V) (h : i ∉ t.indices) :
    t.put i v = t := by
  have he : t.cells.size ≤ t.indices.idxOf i := by
    rw [List.idxOf_eq_length h, t.size_eq]
    exact Nat.le_refl _
  unfold put
  simp [Array.setIfInBounds_eq_of_size_le he]

theorem lookup_outside (t : BoundedArray K V) (i : K) (h : i ∉ t.indices) :
    t.lookup i = none := by
  have he : t.cells.size ≤ t.indices.idxOf i := by
    rw [List.idxOf_eq_length h, t.size_eq]
    exact Nat.le_refl _
  simp [lookup, Array.getElem?_eq_none he]

theorem lookup_put (t : BoundedArray K V) (i : K) (v : V) (j : K) :
    (t.put i v).lookup j =
      if i = j ∧ t.hasIndex i = true then some v else t.lookup j := by
  by_cases hi : i ∈ t.indices
  · have hin : t.hasIndex i = true := decide_eq_true hi
    have hlt : t.indices.idxOf i < t.cells.size := by
      rw [t.size_eq]
      exact List.idxOf_lt_length_of_mem hi
    change (t.cells.setIfInBounds (t.indices.idxOf i) (some v))[t.indices.idxOf j]?.join = _
    by_cases he : i = j
    · subst j; simp [hin, Array.getElem?_setIfInBounds_self_of_lt hlt]
    · rw [Array.getElem?_setIfInBounds_ne (Ix.idxOf_ne hi he), if_neg (fun h => he h.1)]
      rfl
  · have hout : t.hasIndex i = false := decide_eq_false hi
    simp [put_outside t i v hi, hout]

theorem put_overwrite (t : BoundedArray K V) (i : K) (v w : V) :
    (t.put i v).put i w = t.put i w := by
  simp [put, indices, Array.setIfInBounds_setIfInBounds]

theorem put_commute (t : BoundedArray K V) (i j : K) (v w : V) (hne : i ≠ j) :
    (t.put i v).put j w = (t.put j w).put i v := by
  by_cases hi : i ∈ t.indices
  · have h := Array.setIfInBounds_comm (xs := t.cells) (some v) (some w) (Ix.idxOf_ne hi hne)
    simp [indices] at h
    simp [put, indices, h]
  · rw [put_outside t i v hi, put_outside (t.put j w) i v hi]

def ops [Min K] [Max K] : TableOps K V (BoundedArray K V) :=
  ⟨fromList?, lookup, put, hasIndex⟩

theorem laws [Min K] [Max K] : TableLaws (ops (K := K) (V := V)) :=
  ops.laws_of_lookup (fun _ _ _ _ => rfl) lookup_put

end BoundedArray
end Topic18
