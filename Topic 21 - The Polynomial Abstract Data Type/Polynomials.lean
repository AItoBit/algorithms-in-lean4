import Init

/-!
# Topic 21 · The polynomial abstract data type

Based on José A. Alonso Jiménez's lecture notes.
https://jaalonso.github.io/materias/PFconHaskell/temas/tema-21.html

Coefficients are arbitrary-precision integers and exponents are natural
numbers. We use the lecture's convention that the zero polynomial has
degree zero. Every representation has an executable, verified conversion
to a canonical finite coefficient function.
-/

set_option autoImplicit false

namespace Topic21

/-! ## 1. Interface and six laws -/

structure PolyOps (P : Type) where
  zero : P
  isZero : P → Bool
  cons : Nat → Int → P → P
  degree : P → Nat
  lead : P → Int
  rest : P → P

structure PolyLaws {P : Type} (o : PolyOps P) : Prop where
  isZero_zero : o.isZero o.zero = true
  nonzero (n : Nat) (b : Int) (p : P) : n > o.degree p → b ≠ 0 →
    o.isZero (o.cons n b p) = false
  reconstruct (p : P) : o.cons (o.degree p) (o.lead p) (o.rest p) = p
  degree_cons (n : Nat) (b : Int) (p : P) : n > o.degree p → b ≠ 0 →
    o.degree (o.cons n b p) = n
  lead_cons (n : Nat) (b : Int) (p : P) : n > o.degree p → b ≠ 0 →
    o.lead (o.cons n b p) = b
  rest_cons (n : Nat) (b : Int) (p : P) : n > o.degree p → b ≠ 0 →
    o.rest (o.cons n b p) = p

/-- Finite support together with the actual highest nonzero degree, if positive. -/
structure Poly where
  coeff : Nat → Int
  degree : Nat
  above : ∀ i, degree < i → coeff i = 0
  leading : 0 < degree → coeff degree ≠ 0

namespace Poly

theorem ext {p q : Poly} (h : ∀ i, p.coeff i = q.coeff i) : p = q := by
  have eq : p.degree = q.degree := by
    apply Nat.le_antisymm
    · apply Nat.le_of_not_gt
      intro ht
      exact p.leading (by omega) ((h _).trans (q.above _ (by omega)))
    · apply Nat.le_of_not_gt
      intro ht
      exact q.leading (by omega) ((h _).symm.trans (p.above _ (by omega)))
  cases p
  cases q
  cases eq
  cases funext h
  rfl

/-- Drop leading zeroes, including a full cancellation of the highest terms. -/
def normalize (f : Nat → Int) : (d : Nat) → (∀ i, d < i → f i = 0) → Poly
  | 0, h => ⟨f, 0, h, fun h0 => False.elim (Nat.lt_irrefl _ h0)⟩
  | d + 1, h =>
    if hc : f (d+1) = 0 then
      normalize f d (by
        intro i hi
        by_cases e : i = d + 1
        · exact e.symm ▸ hc
        · exact h i (by omega))
    else ⟨f, d+1, h, fun _ => hc⟩

@[simp] theorem coeff_normalize (f : Nat → Int) (d : Nat) (h : ∀ i, d < i → f i = 0) :
    (normalize f d h).coeff = f := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [normalize]
    split
    · exact ih _
    · rfl

def zero : Poly := ⟨fun _ => 0, 0, fun _ _ => rfl, fun h => False.elim (Nat.lt_irrefl _ h)⟩

def lead (p : Poly) : Int := p.coeff p.degree
def isZero (p : Poly) : Bool := decide (p.lead = 0)

def cons (n : Nat) (b : Int) (p : Poly) : Poly :=
  normalize (fun i => (if i = n then b else 0) + p.coeff i) (max n p.degree) (by
    intro i hi
    dsimp only
    rw [if_neg (by omega), p.above i (by omega), Int.zero_add])

def rest (p : Poly) : Poly :=
  normalize (fun i => if i = p.degree then 0 else p.coeff i) p.degree (by
    intro i hi
    dsimp only
    rw [if_neg (by omega), p.above i hi])

@[simp] theorem coeff_cons (n : Nat) (b : Int) (p : Poly) (i : Nat) :
    (cons n b p).coeff i = (if i = n then b else 0) + p.coeff i := by
  unfold cons
  rw [coeff_normalize]

@[simp] theorem coeff_rest (p : Poly) (i : Nat) :
    p.rest.coeff i = if i = p.degree then 0 else p.coeff i := by
  unfold rest
  rw [coeff_normalize]

theorem isZero_iff (p : Poly) : p.isZero = true ↔ p = zero := by
  constructor
  · intro h
    have hc : p.coeff p.degree = 0 := of_decide_eq_true h
    have hd : p.degree = 0 := Nat.eq_zero_of_not_pos (fun hn => p.leading hn hc)
    apply ext
    intro i
    by_cases e : i = p.degree
    · exact e.symm ▸ hc
    · exact p.above i (by omega)
  · rintro rfl
    rfl

theorem reconstruct (p : Poly) : cons p.degree p.lead p.rest = p := by
  apply ext
  intro i
  rw [coeff_cons, coeff_rest]
  by_cases e : i = p.degree <;> simp [e, lead]

theorem degree_cons {n : Nat} {b : Int} {p : Poly} (hn : n > p.degree) (hb : b ≠ 0) :
    (cons n b p).degree = n := by
  have hnz : (cons n b p).coeff n ≠ 0 := by
    rw [coeff_cons, if_pos rfl, p.above n hn, Int.add_zero]
    exact hb
  have lo : n ≤ (cons n b p).degree :=
    Nat.le_of_not_gt fun h => hnz ((cons n b p).above n h)
  apply Nat.le_antisymm _ lo
  apply Nat.le_of_not_gt
  intro h
  apply (cons n b p).leading (by omega)
  rw [coeff_cons, if_neg (by omega), p.above _ (by omega), Int.zero_add]

theorem lead_cons {n : Nat} {b : Int} {p : Poly} (hn : n > p.degree) (hb : b ≠ 0) :
    (cons n b p).lead = b := by
  rw [lead, degree_cons hn hb, coeff_cons, if_pos rfl, p.above _ hn, Int.add_zero]

theorem rest_cons {n : Nat} {b : Int} {p : Poly} (hn : n > p.degree) (hb : b ≠ 0) :
    (cons n b p).rest = p := by
  apply ext
  intro i
  rw [coeff_rest, degree_cons hn hb, coeff_cons]
  by_cases e : i = n
  · subst i
    rw [if_pos rfl, p.above _ hn]
  · rw [if_neg e, if_neg e, Int.zero_add]

def ops : PolyOps Poly := ⟨zero, isZero, cons, degree, lead, rest⟩

theorem laws : PolyLaws ops where
  isZero_zero := rfl
  nonzero n b p hn hb := by
    change (cons n b p).isZero = false
    unfold isZero
    rw [lead_cons hn hb, decide_eq_false hb]
  reconstruct := reconstruct
  degree_cons _ _ _ := degree_cons
  lead_cons _ _ _ := lead_cons
  rest_cons _ _ _ := rest_cons

end Poly

/-! ## 2–3. Concrete data and the three checked representations -/

/-- The algebraic representation stores only nonzero terms, highest first. -/
inductive Terms where
  | zero
  | term (exponent : Nat) (coefficient : Int) (tail : Terms)
  deriving DecidableEq, Repr

namespace Terms

def read : Terms → Poly
  | .zero => Poly.zero
  | .term n b t => Poly.cons n b t.read

def writeBelow (p : Poly) : Nat → Terms
  | 0 => .zero
  | n+1 =>
    if p.coeff n = 0 then writeBelow p n
    else .term n (p.coeff n) (writeBelow p n)

def write (p : Poly) : Terms := writeBelow p (p.degree + 1)

theorem coeff_read_writeBelow (p : Poly) (n i : Nat) :
    (writeBelow p n).read.coeff i = if i < n then p.coeff i else 0 := by
  induction n with
  | zero => rw [if_neg (Nat.not_lt_zero _)]; rfl
  | succ n ih =>
    rw [writeBelow]
    split
    · next hz =>
      rw [ih]
      by_cases h : i = n
      · subst i; simp [hz]
      · simp only [show i < n + 1 ↔ i < n by omega]
    · rw [read, Poly.coeff_cons, ih]
      by_cases h : i = n
      · subst i; simp
      · simp only [if_neg h, Int.zero_add, show i < n + 1 ↔ i < n by omega]

theorem read_write (p : Poly) : read (write p) = p := by
  apply Poly.ext
  intro i
  rw [write, coeff_read_writeBelow]
  split
  · rfl
  · exact (p.above _ (by omega)).symm

/-- Conversion to the sparse list of degree-coefficient pairs in §2.3. -/
def pairs : Terms → List (Nat × Int)
  | .zero => []
  | .term n b t => (n,b) :: t.pairs

def ofPairs : List (Nat × Int) → Terms
  | [] => .zero
  | (n,b) :: t => .term n b (ofPairs t)

theorem ofPairs_pairs (t : Terms) : ofPairs t.pairs = t := by
  induction t with
  | zero => rfl
  | term n b _ ih => exact congrArg (term n b) ih

def showTerm (n : Nat) (b : Int) : String :=
  if n = 0 then toString b
  else if n = 1 then s!"{b}*x"
  else if b = 1 then s!"x^{n}" else s!"{b}*x^{n}"

def render (t : Terms) : String :=
  match t with
  | .zero => "0"
  | .term .. => String.intercalate " + " (t.pairs.map fun (n,b) => showTerm n b)

end Terms

instance : ToString Poly := ⟨fun p => (Terms.write p).render⟩

namespace Dense

/-- Include internal zeroes. The last entry is the constant coefficient. -/
def writeBelow (p : Poly) : Nat → List Int
  | 0 => []
  | n+1 => p.coeff n :: writeBelow p n

def write (p : Poly) : List Int :=
  if p.isZero then [] else writeBelow p (p.degree + 1)

def read : List Int → Poly
  | [] => Poly.zero
  | b :: bs => Poly.cons bs.length b (read bs)

theorem length_writeBelow (p : Poly) (n : Nat) : (writeBelow p n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

theorem coeff_read_writeBelow (p : Poly) (n i : Nat) :
    (read (writeBelow p n)).coeff i = if i < n then p.coeff i else 0 := by
  induction n with
  | zero => rw [if_neg (Nat.not_lt_zero _)]; rfl
  | succ n ih =>
    rw [writeBelow, read, Poly.coeff_cons, length_writeBelow, ih]
    by_cases h : i = n
    · subst i; simp
    · simp only [if_neg h, Int.zero_add, show i < n + 1 ↔ i < n by omega]

theorem read_write (p : Poly) : read (write p) = p := by
  rw [write]
  split
  · next h => exact (p.isZero_iff.mp h).symm
  · apply Poly.ext
    intro i
    rw [coeff_read_writeBelow]
    split
    · rfl
    · exact (p.above _ (by omega)).symm

end Dense

/-- A codec must round-trip every polynomial, with no bound on its degree. -/
structure Codec (R : Type) where
  write : Poly → R
  read : R → Poly
  roundTrip : ∀ p, read (write p) = p

def algebraic : Codec Terms := ⟨Terms.write, Terms.read, Terms.read_write⟩
def dense : Codec (List Int) := ⟨Dense.write, Dense.read, Dense.read_write⟩
def sparse : Codec (List (Nat × Int)) where
  write p := (Terms.write p).pairs
  read xs := (Terms.ofPairs xs).read
  roundTrip p := by rw [Terms.ofPairs_pairs, Terms.read_write]

/-- Only canonical payloads inhabit the public type. There is no cached polynomial. -/
structure Encoded {R : Type} (c : Codec R) where
  data : R
  canonical : c.write (c.read data) = data

namespace Codec
variable {R : Type} (c : Codec R)

def encode (p : Poly) : Encoded c := ⟨c.write p, by rw [c.roundTrip]⟩
def decode (p : Encoded c) : Poly := c.read p.data

@[simp] theorem decode_encode (p : Poly) : c.decode (c.encode p) = p := c.roundTrip p

@[simp] theorem encode_decode (p : Encoded c) : c.encode (c.decode p) = p := by
  cases p with
  | mk data h =>
    have he : ∀ a b : Encoded c, a.data = b.data → a = b := by
      intro a b
      cases a; cases b
      rintro rfl
      rfl
    exact he _ _ h

def ops : PolyOps (Encoded c) where
  zero := c.encode Poly.zero
  isZero p := (c.decode p).isZero
  cons n b p := c.encode (Poly.cons n b (c.decode p))
  degree p := (c.decode p).degree
  lead p := (c.decode p).lead
  rest p := c.encode (c.decode p).rest

theorem laws : PolyLaws c.ops where
  isZero_zero := by simp only [ops, decode_encode]; rfl
  nonzero n b p hn hb := by
    simp only [ops, decode_encode]
    exact Poly.laws.nonzero n b (c.decode p) hn hb
  reconstruct p := by simp only [ops, decode_encode, Poly.reconstruct, encode_decode]
  degree_cons n b p hn hb := by
    simp only [ops, decode_encode]
    exact Poly.degree_cons hn hb
  lead_cons n b p hn hb := by
    simp only [ops, decode_encode]
    exact Poly.lead_cons hn hb
  rest_cons n b p hn hb := by
    simp only [ops, decode_encode, Poly.rest_cons (p := c.decode p) (n := n) hn hb, encode_decode]

end Codec

instance {R : Type} {c : Codec R} : ToString (Encoded c) := ⟨fun p => toString (c.decode p)⟩

/-! ## 4. Operations on arbitrary integer polynomials -/

namespace Poly

def term (n : Nat) (b : Int) : Poly := cons n b zero
def leadingTerm (p : Poly) : Poly := term p.degree p.lead
def one : Poly := term 0 1

@[simp] theorem coeff_zero (i : Nat) : zero.coeff i = 0 := rfl
@[simp] theorem coeff_term (n : Nat) (b : Int) (i : Nat) :
    (term n b).coeff i = if i = n then b else 0 := by
  rw [term, coeff_cons, coeff_zero, Int.add_zero]

def add (p q : Poly) : Poly :=
  normalize (fun i => p.coeff i + q.coeff i) (max p.degree q.degree) (by
    intro i hi
    dsimp only
    rw [p.above _ (by omega), q.above _ (by omega), Int.zero_add])

@[simp] theorem coeff_add (p q : Poly) (i : Nat) :
    (add p q).coeff i = p.coeff i + q.coeff i := by
  unfold add
  rw [coeff_normalize]

theorem zero_add (p : Poly) : add zero p = p := by
  apply ext
  intro i
  rw [coeff_add, coeff_zero, Int.zero_add]

theorem add_comm (p q : Poly) : add p q = add q p := by
  apply ext
  intro i
  rw [coeff_add, coeff_add, Int.add_comm]

/-- Inclusive finite sum from 0 to n. -/
def sumTo (f : Nat → Int) : Nat → Int
  | 0 => f 0
  | n+1 => sumTo f n + f (n+1)

theorem sumTo_congr {f g : Nat → Int} {n : Nat} (h : ∀ i, i ≤ n → f i = g i) :
    sumTo f n = sumTo g n := by
  induction n with
  | zero => exact h 0 (Nat.le_refl _)
  | succ n ih =>
    rw [sumTo, sumTo, h _ (Nat.le_refl _), ih (fun i hi => h i (by omega))]

theorem sumTo_zero {f : Nat → Int} {n : Nat} (h : ∀ i, i ≤ n → f i = 0) :
    sumTo f n = 0 := by
  induction n with
  | zero => exact h 0 (Nat.le_refl _)
  | succ n ih =>
    rw [sumTo, h _ (Nat.le_refl _), Int.add_zero]
    exact ih fun i hi => h i (by omega)

theorem sumTo_add (f g : Nat → Int) (n : Nat) :
    sumTo (fun i => f i + g i) n = sumTo f n + sumTo g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumTo, sumTo.eq_2 f, sumTo.eq_2 g, ih]
    omega

theorem sumTo_shift (f : Nat → Int) (n : Nat) :
    sumTo f (n+1) = f 0 + sumTo (fun i => f (i+1)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumTo, ih, sumTo.eq_2 (fun i => f (i+1)), Int.add_assoc]

theorem sumTo_reverse (f : Nat → Int) (n : Nat) :
    sumTo (fun i => f (n-i)) n = sumTo f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumTo_shift, sumTo.eq_2 f]
    simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
    rw [ih, Int.add_comm]

/-- The coefficient of x^n is the sum of all products of terms of total degree n. -/
def mul (p q : Poly) : Poly :=
  normalize (fun n => sumTo (fun i => p.coeff i * q.coeff (n-i)) n)
    (p.degree + q.degree) (by
      intro n hn
      apply sumTo_zero
      intro i hi
      dsimp only
      by_cases h : p.degree < i
      · rw [p.above _ h, Int.zero_mul]
      · rw [q.above _ (by omega), Int.mul_zero])

def mulByTerm (t p : Poly) : Poly := mul t.leadingTerm p

@[simp] theorem coeff_mul (p q : Poly) (n : Nat) :
    (mul p q).coeff n = sumTo (fun i => p.coeff i * q.coeff (n-i)) n := by
  unfold mul
  rw [coeff_normalize]

theorem mul_comm (p q : Poly) : mul p q = mul q p := by
  apply ext
  intro n
  rw [coeff_mul, coeff_mul, ← sumTo_reverse (fun i => q.coeff i * p.coeff (n-i)) n]
  apply sumTo_congr
  intro i hi
  dsimp only
  rw [show n - (n - i) = i by omega, Int.mul_comm]

theorem mul_add (p q r : Poly) : mul p (add q r) = add (mul p q) (mul p r) := by
  apply ext
  intro n
  rw [coeff_mul, coeff_add, coeff_mul, coeff_mul, ← sumTo_add]
  apply sumTo_congr
  intro i _
  dsimp only
  rw [coeff_add, Int.mul_add]

theorem mul_one (p : Poly) : mul p one = p := by
  apply ext
  intro n
  rw [coeff_mul, one]
  cases n with
  | zero => rw [sumTo, coeff_term, if_pos rfl, Int.mul_one]
  | succ n =>
    rw [sumTo, coeff_term, if_pos (Nat.sub_self _), Int.mul_one]
    rw [sumTo_zero, Int.zero_add]
    intro i hi
    dsimp only
    rw [coeff_term, if_neg (by omega), Int.mul_zero]

def eval (p : Poly) (x : Int) : Int := sumTo (fun i => p.coeff i * x ^ i) p.degree
def isRoot (x : Int) (p : Poly) : Bool := decide (p.eval x = 0)

theorem isRoot_iff (x : Int) (p : Poly) : isRoot x p = true ↔ p.eval x = 0 :=
  decide_eq_true_iff

def derivative (p : Poly) : Poly :=
  normalize (fun i => Int.ofNat (i + 1) * p.coeff (i+1)) (p.degree - 1) (by
    intro i hi
    dsimp only
    rw [p.above _ (by omega), Int.mul_zero])

@[simp] theorem coeff_derivative (p : Poly) (i : Nat) :
    p.derivative.coeff i = Int.ofNat (i + 1) * p.coeff (i+1) := by
  unfold derivative
  rw [coeff_normalize]

theorem derivative_add (p q : Poly) : (add p q).derivative = add p.derivative q.derivative := by
  apply ext
  intro i
  rw [coeff_derivative, coeff_add, coeff_add, coeff_derivative, coeff_derivative, Int.mul_add]

end Poly

/-! Each identity also holds as literal equality of the encoded outputs. -/

namespace Codec
variable {R : Type} (c : Codec R)

def term (n : Nat) (b : Int) := c.encode (Poly.term n b)
def leadingTerm (p : Encoded c) := c.encode (c.decode p).leadingTerm
def add (p q : Encoded c) := c.encode (Poly.add (c.decode p) (c.decode q))
def mulByTerm (t p : Encoded c) := c.encode (Poly.mulByTerm (c.decode t) (c.decode p))
def mul (p q : Encoded c) := c.encode (Poly.mul (c.decode p) (c.decode q))
def one := c.encode Poly.one
def eval (p : Encoded c) (x : Int) := (c.decode p).eval x
def isRoot (x : Int) (p : Encoded c) := (c.decode p).isRoot x
def derivative (p : Encoded c) := c.encode (c.decode p).derivative

theorem zero_add (p : Encoded c) : c.add c.ops.zero p = p := by
  simp only [add, ops, decode_encode, Poly.zero_add, encode_decode]

theorem add_comm (p q : Encoded c) : c.add p q = c.add q p :=
  congrArg c.encode (Poly.add_comm _ _)

theorem mul_comm (p q : Encoded c) : c.mul p q = c.mul q p :=
  congrArg c.encode (Poly.mul_comm _ _)

theorem mul_add (p q r : Encoded c) : c.mul p (c.add q r) = c.add (c.mul p q) (c.mul p r) := by
  simp only [mul, add, decode_encode, Poly.mul_add]

theorem mul_one (p : Encoded c) : c.mul p c.one = p := by
  simp only [mul, one, decode_encode, Poly.mul_one, encode_decode]

theorem derivative_add (p q : Encoded c) :
    c.derivative (c.add p q) = c.add (c.derivative p) (c.derivative q) := by
  simp only [derivative, add, decode_encode, Poly.derivative_add]

end Codec
end Topic21
