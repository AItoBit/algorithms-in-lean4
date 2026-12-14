import Std

/-!
# Topic 28 · Algorithm complexity analysis

Based on the lecture by José A. Alonso Jiménez.
https://jaalonso.github.io/materias/PFconHaskell/temas/tema-28.html

Sizes and operation counts are natural numbers. The cost functions count
specified unit operations in the source recurrences. They make no assumption
that Lean's arbitrary-precision arithmetic has constant running time.
-/

set_option autoImplicit false

namespace Topic28

abbrev Cost := Nat → Nat

/-! ## 1. Landau notation for nonnegative, integer-valued costs -/

def BigO (f g : Cost) : Prop :=
  ∃ c n₀ : Nat, ∀ n, n₀ ≤ n → f n ≤ c * g n

def Theta (f g : Cost) : Prop := BigO f g ∧ BigO g f

/-- Proper inclusion of the corresponding Big-O classes. -/
def SlowerGrowth (f g : Cost) : Prop := BigO f g ∧ ¬ BigO g f

namespace BigO

variable {f g h k : Cost}

theorem of_le (p : ∀ n, f n ≤ g n) : BigO f g :=
  ⟨1, 0, fun n _ => by rw [Nat.one_mul]; exact p n⟩

theorem refl (f : Cost) : BigO f f := of_le (fun _ => Nat.le_refl _)

theorem trans (p : BigO f g) (q : BigO g h) : BigO f h := by
  obtain ⟨a, m, hp⟩ := p
  obtain ⟨b, l, hq⟩ := q
  refine ⟨a*b, max m l, fun n hn => ?_⟩
  rw [Nat.mul_assoc]
  exact Nat.le_trans (hp n (by omega)) (Nat.mul_le_mul_left a (hq n (by omega)))

theorem add_same (p : BigO f h) (q : BigO g h) : BigO (fun n => f n + g n) h := by
  obtain ⟨a, m, hp⟩ := p
  obtain ⟨b, l, hq⟩ := q
  refine ⟨a+b, max m l, fun n hn => ?_⟩
  rw [Nat.add_mul]
  exact Nat.add_le_add (hp n (by omega)) (hq n (by omega))

theorem add (p : BigO f h) (q : BigO g k) :
    BigO (fun n => f n + g n) (fun n => h n + k n) :=
  (p.trans (of_le (g := fun n => h n + k n) fun _ => Nat.le_add_right _ _)).add_same
    (q.trans (of_le fun _ => Nat.le_add_left _ _))

theorem mul (p : BigO f h) (q : BigO g k) :
    BigO (fun n => f n * g n) (fun n => h n * k n) := by
  obtain ⟨a, m, hp⟩ := p
  obtain ⟨b, l, hq⟩ := q
  refine ⟨a*b, max m l, fun n hn => ?_⟩
  calc
    _ ≤ (a * h n) * (b * k n) := Nat.mul_le_mul (hp n (by omega)) (hq n (by omega))
    _ = _ := by ac_rfl

theorem scale (p : BigO f g) (a : Nat) : BigO (fun n => a * f n) g := by
  obtain ⟨c, m, h⟩ := p
  exact ⟨a*c, m, fun n hn => by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left a (h n hn)⟩

theorem pow (p : BigO f g) (a : Nat) :
    BigO (fun n => f n ^ a) (fun n => g n ^ a) := by
  obtain ⟨c, m, h⟩ := p
  exact ⟨c^a, m, fun n hn => by rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left (h n hn) _⟩

theorem sum_max (f g : Cost) :
    Theta (fun n => f n + g n) (fun n => max (f n) (g n)) :=
  ⟨add_same (of_le fun _ => Nat.le_max_left _ _) (of_le fun _ => Nat.le_max_right _ _),
    of_le fun _ => Nat.max_le.mpr ⟨Nat.le_add_right _ _, Nat.le_add_left _ _⟩⟩

theorem scale_equiv (f : Cost) {a : Nat} (ha : 0 < a) :
    Theta (fun n => a * f n) f :=
  ⟨(refl f).scale a, of_le (fun n => Nat.le_mul_of_pos_left (f n) ha)⟩

theorem classes_equal (p : Theta f g) : BigO h f ↔ BigO h g :=
  ⟨fun q => q.trans p.1, fun q => q.trans p.2⟩

/-- For an eventually positive denominator, an eventual upper bound on
the integer ratios is equivalent to Big-O. No division at zero is needed. -/
theorem bounded_ratios (hpos : ∃ n₀, ∀ n ≥ n₀, 0 < g n) :
    BigO f g ↔ ∃ k m : Nat, ∀ n ≥ m, f n / g n < k := by
  obtain ⟨l, hl⟩ := hpos
  constructor
  · rintro ⟨c, m, h⟩
    refine ⟨c+1, max l m, fun n hn => ?_⟩
    rw [Nat.div_lt_iff_lt_mul (hl n (by omega)), Nat.add_mul, Nat.one_mul]
    have := h n (by omega)
    have := hl n (by omega)
    omega
  · rintro ⟨c, m, h⟩
    exact ⟨c, max l m, fun n hn =>
      Nat.le_of_lt ((Nat.div_lt_iff_lt_mul (hl n (by omega))).mp (h n (by omega)))⟩

end BigO

/-! ## 2. Growth rates and strict inclusions -/

def constant : Cost := fun _ => 1
def logarithmic : Cost := Nat.log2
def linear : Cost := fun n => n
def linearithmic : Cost := fun n => n * n.log2
def quadratic : Cost := fun n => n^2
def cubic : Cost := fun n => n^3
def exponential (a : Nat) : Cost := fun n => a^n

/-- Signed values are compared via their absolute values. -/
def polynomialExample (n : Nat) : Nat := (3 * (n : Int)^2 + 5 * n - 7).natAbs

theorem polynomial_order : Theta polynomialExample quadratic := by
  have bounds (n : Nat) (hn : 2 ≤ n) :
      n^2 ≤ polynomialExample n ∧ polynomialExample n ≤ 8 * n^2 := by
    have h : n ≤ n*n := Nat.le_mul_of_pos_left n (by omega)
    have h' : 4 ≤ n*n := Nat.mul_le_mul hn hn
    unfold polynomialExample
    rw [show (n : Int)^2 = ((n*n : Nat) : Int) by
      rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul, Int.natCast_mul], Nat.pow_two]
    omega
  exact ⟨⟨8, 2, fun n hn => (bounds n hn).2⟩,
         ⟨1, 2, fun n hn => by rw [Nat.one_mul]; exact (bounds n hn).1⟩⟩

theorem constant_lt_log : SlowerGrowth constant logarithmic := by
  constructor
  · refine ⟨1, 2, fun n hn => ?_⟩
    rw [Nat.one_mul]
    exact (Nat.le_log2 (by omega : n ≠ 0)).mpr hn
  · rintro ⟨c, m, h⟩
    have hn := Nat.lt_two_pow_self (n := c + m + 1)
    have p := h (2 ^ (c + m + 1)) (by omega)
    simp only [logarithmic, constant, Nat.mul_one, Nat.log2_two_pow] at p
    omega

theorem square_le_two_pow (n : Nat) (hn : 4 ≤ n) : n*n ≤ 2^n := by
  induction hn with
  | refl => decide
  | @step n hn ih =>
    change 4 ≤ n at hn
    have h := Nat.mul_le_mul_right n hn
    rw [Nat.pow_succ, Nat.succ_mul, Nat.mul_succ]
    omega

theorem log_lt_linear : SlowerGrowth logarithmic linear := by
  refine ⟨BigO.of_le Nat.log2_le_self, ?_⟩
  rintro ⟨c, m, h⟩
  let k := c + m + 4
  have hk : 4 ≤ k := by unfold k; omega
  have hm : m ≤ 2^k := Nat.le_trans (by unfold k; omega : m ≤ k) (Nat.le_of_lt Nat.lt_two_pow_self)
  have hc := h (2^k) hm
  simp only [linear, logarithmic, Nat.log2_two_pow] at hc
  have := Nat.le_of_mul_le_mul_right (Nat.le_trans (square_le_two_pow k hk) hc) (by omega)
  unfold k at *
  omega

theorem SlowerGrowth.times_n {f g : Cost} (h : SlowerGrowth f g) :
    SlowerGrowth (fun n => n * f n) (fun n => n * g n) := by
  refine ⟨(BigO.refl linear).mul h.1, ?_⟩
  rintro ⟨c, m, p⟩
  apply h.2
  refine ⟨c, m+1, fun n hn => ?_⟩
  have q := p n (by omega)
  rw [Nat.mul_left_comm] at q
  exact Nat.le_of_mul_le_mul_left q (by omega)

theorem linear_lt_linearithmic : SlowerGrowth linear linearithmic := by
  simpa [linear, constant, linearithmic, logarithmic] using constant_lt_log.times_n

theorem linearithmic_lt_quadratic : SlowerGrowth linearithmic quadratic := by
  unfold linearithmic quadratic
  simp only [Nat.pow_two]
  exact log_lt_linear.times_n

theorem linear_lt_quadratic : SlowerGrowth linear quadratic :=
  ⟨linear_lt_linearithmic.1.trans linearithmic_lt_quadratic.1,
    fun h => linear_lt_linearithmic.2 (linearithmic_lt_quadratic.1.trans h)⟩

theorem quadratic_lt_cubic : SlowerGrowth quadratic cubic := by
  unfold quadratic cubic
  have he : (fun n : Nat => n^3) = (fun n => n * n^2) := by
    funext n; rw [Nat.pow_succ, Nat.mul_comm]
  rw [he]
  simp only [Nat.pow_two]
  simpa only [linear, quadratic, Nat.pow_two] using linear_lt_quadratic.times_n

theorem fourth_le_two_pow (n : Nat) (hn : 16 ≤ n) : n^4 ≤ 2^n := by
  induction hn with
  | refl => decide
  | @step n hn ih =>
    change 16 ≤ n at hn
    have e : (n+1)*16 ≤ n*17 := by omega
    have p := Nat.pow_le_pow_left e 4
    rw [Nat.mul_pow, Nat.mul_pow] at p
    apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 16^4)
    rw [Nat.pow_succ]
    calc
      _ ≤ n^4 * 17^4 := p
      _ ≤ n^4 * (2 * 16^4) := Nat.mul_le_mul_left _ (by decide)
      _ = n^4 * 2 * 16^4 := (Nat.mul_assoc _ _ _).symm
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ih)

theorem cubic_lt_exponential : SlowerGrowth cubic (exponential 2) := by
  constructor
  · refine ⟨1, 16, fun n hn => ?_⟩
    rw [Nat.one_mul]
    exact Nat.le_trans (Nat.pow_le_pow_right (by omega : n > 0) (by decide : 3 ≤ 4))
      (fourth_le_two_pow n hn)
  · rintro ⟨c, m, p⟩
    let n := c + m + 16
    have hn : 16 ≤ n := by unfold n; omega
    have h := Nat.le_trans (fourth_le_two_pow n hn) (p n (by unfold n; omega))
    change n^4 ≤ c * n^3 at h
    rw [show n^4 = n*n^3 by rw [Nat.mul_comm, ← Nat.pow_succ]] at h
    have := Nat.le_of_mul_le_mul_right h (Nat.pow_pos (by omega))
    unfold n at *
    omega

theorem two_pow_lt_three_pow : SlowerGrowth (exponential 2) (exponential 3) := by
  refine ⟨BigO.of_le (Nat.pow_le_pow_left (by decide : 2 ≤ 3)), ?_⟩
  have bound (n : Nat) (hn : 2 ≤ n) : n * 2^n ≤ 3^n := by
    induction hn with
    | refl => decide
    | @step n hn ih =>
      rw [Nat.pow_succ, Nat.pow_succ, ← Nat.mul_assoc, Nat.succ_mul]
      have h := Nat.mul_le_mul_right (2^n) hn
      omega
  rintro ⟨c,m,h⟩
  let n := c+m+2
  have e := Nat.le_trans (bound n (by unfold n; omega)) (h n (by unfold n; omega))
  have := Nat.le_of_mul_le_mul_right e (Nat.pow_pos (by decide))
  unfold n at *
  omega

/-! ## 3–5. Recursive summation, the closed formula and nested summation -/

def sum : Nat → Nat
  | 0 => 0
  | n+1 => n + 1 + sum n

def sumFormula (n : Nat) : Nat := n * (n+1) / 2

def sumOfSums : Nat → Nat
  | 0 => 0
  | n+1 => sum (n+1) + sumOfSums n

theorem twice_sum (n : Nat) : 2 * sum n = n * (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum, Nat.mul_add, ih]
    grind

theorem sum_eq_formula (n : Nat) : sum n = sumFormula n := by
  rw [sumFormula, ← twice_sum, Nat.mul_div_cancel_left _ (by decide)]

theorem six_sumOfSums (n : Nat) : 6 * sumOfSums n = n * (n+1) * (n+2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumOfSums, Nat.mul_add, ih,
      show 6 * sum (n+1) = 3 * (2 * sum (n+1)) from Nat.mul_assoc 3 2 _,
      twice_sum]
    grind

/-- Count additions in the recursive sum. -/
def sumCost : Cost
  | 0 => 0
  | n+1 => 1 + sumCost n

/-- One fixed formula evaluation. Its number of arithmetic operations is constant. -/
def formulaCost : Cost := fun _ => 1

/-- Count the inner additions, as in the recurrence of §5.5. -/
def nestedCost : Cost
  | 0 => 0
  | n+1 => sumCost (n+1) + nestedCost n

theorem sumCost_exact (n : Nat) : sumCost n = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumCost, ih, Nat.add_comm]

theorem sum_linear : BigO sumCost linear :=
  BigO.of_le (fun n => by simp [sumCost_exact, linear])

theorem formula_constant : BigO formulaCost constant := BigO.refl _

theorem nestedCost_exact (n : Nat) : nestedCost n = sumFormula n := by
  rw [← sum_eq_formula]
  induction n with
  | zero => rfl
  | succ n ih => rw [nestedCost, sumCost_exact, ih, sum]

theorem nestedCost_bound (n : Nat) : nestedCost n ≤ n^2 := by
  rw [nestedCost_exact, ← sum_eq_formula, Nat.pow_two]
  have h := twice_sum n
  rw [Nat.mul_succ] at h
  cases n with
  | zero => exact Nat.le_refl _
  | succ k =>
    have := Nat.le_mul_of_pos_left (k+1) (by omega : 0 < k+1)
    omega

theorem nested_quadratic : BigO nestedCost quadratic := BigO.of_le nestedCost_bound

/-! ## 6. Heron's iteration

The unshared expression tree has two subcalls per step. The cost counts
leaves of that tree, independently of any compiler optimizations.
-/

def heron (x : Float32) : Nat → Float32
  | 0 => 1
  | n+1 => (x / heron x n + heron x n) / 2

def heronShared (x : Float32) : Nat → Float32
  | 0 => 1
  | n+1 =>
    let y := heronShared x n
    (x / y + y) / 2

theorem heron_eq_shared (x : Float32) (n : Nat) : heron x n = heronShared x n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [heron, heronShared, ih]

def heronCost : Cost
  | 0 => 1
  | n+1 => 2 * heronCost n

theorem heronCost_exact (n : Nat) : heronCost n = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [heronCost, ih, Nat.pow_succ, Nat.mul_comm]

theorem heron_exponential : BigO heronCost (exponential 2) :=
  BigO.of_le (fun n => by simp [heronCost_exact, exponential])

/-! ## 7. Exponentiation by squaring -/

def power (x : Int) (n : Nat) : Int :=
  if _h : n = 0 then 1
  else
    let y := power (x*x) (n/2)
    if n % 2 = 0 then y else x * y
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

theorem square_power (x : Int) (k : Nat) : (x*x)^k = x^(k+k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Int.pow_succ, ih, show k+1+(k+1) = k+k+1+1 by omega, Int.pow_succ,
      Int.pow_succ x (k+k), Int.mul_assoc]

theorem power_correct (x : Int) (n : Nat) : power x n = x^n := by
  induction n using Nat.strongRecOn generalizing x with
  | ind n ih =>
    rw [power]
    split
    · subst n; rfl
    · have e := ih (n/2) (Nat.div_lt_self (by omega) (by decide)) (x*x)
      dsimp only
      rw [e, square_power]
      split
      · rw [show n/2 + n/2 = n by omega]
      · rw [Int.mul_comm, ← Int.pow_succ, show n/2 + n/2 + 1 = n by omega]

/-- Number of nonzero exponents visited, including the last exponent 1. -/
def powerCost (n : Nat) : Nat :=
  if _h : n = 0 then 0 else 1 + powerCost (n/2)
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

theorem powerCost_exact (n : Nat) (hn : 0 < n) :
    powerCost n = 1 + n.log2 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [powerCost, dif_neg (by omega), Nat.log2_def]
    split
    · rw [ih (n/2) (Nat.div_lt_self hn (by decide)) (by omega), Nat.add_comm 1 (n/2).log2]
    · have he : n/2 = 0 := by omega
      rw [he, powerCost, dif_pos rfl]

theorem power_logarithmic : BigO powerCost logarithmic := by
  refine ⟨2, 2, fun n hn => ?_⟩
  have h : 1 ≤ n.log2 := (Nat.le_log2 (by omega)).mpr hn
  rw [powerCost_exact n (by omega), logarithmic]
  omega

/-! ## 8. Two list reversals and their different costs -/

universe u
variable {α : Type u}

def reverseSlow : List α → List α
  | [] => []
  | x :: xs => reverseSlow xs ++ [x]

def reverseAux (acc : List α) : List α → List α
  | [] => acc
  | x :: xs => reverseAux (x :: acc) xs

def reverseFast (xs : List α) : List α := reverseAux [] xs

theorem reverseSlow_correct (xs : List α) : reverseSlow xs = xs.reverse := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [reverseSlow, ih, List.reverse_cons]

theorem reverseAux_correct (acc xs : List α) : reverseAux acc xs = xs.reverse ++ acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih => rw [reverseAux, ih, List.reverse_cons, List.append_assoc]; rfl

theorem reverseFast_correct (xs : List α) : reverseFast xs = xs.reverse := by
  rw [reverseFast, reverseAux_correct, List.append_nil]

theorem reversals_agree (xs : List α) : reverseSlow xs = reverseFast xs :=
  (reverseSlow_correct xs).trans (reverseFast_correct xs).symm

def slowCost : Cost
  | 0 => 1
  | n+1 => slowCost n + n + 1

def fastCost : Cost
  | 0 => 1
  | n+1 => 1 + fastCost n

theorem slowCost_exact (n : Nat) : slowCost n = 1 + nestedCost n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [slowCost, nestedCost, sumCost_exact, ih]; omega

theorem fastCost_exact (n : Nat) : fastCost n = 1 + n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fastCost, ih]; omega

theorem reverseSlow_quadratic : BigO slowCost quadratic := by
  refine ⟨2, 1, fun n hn => ?_⟩
  rw [slowCost_exact, quadratic]
  have := nestedCost_bound n
  have := Nat.one_le_pow 2 n hn
  omega

theorem reverseFast_linear : BigO fastCost linear := by
  refine ⟨2, 1, fun n hn => ?_⟩
  rw [fastCost_exact, linear]
  omega

/-! ## 9.1. Simple recurrences

The starting value is arbitrary. A single initial equation alone cannot
imply a constant bound, so the constant recurrence quantifies over all n.
-/

theorem constant_recurrence {t : Cost} {a : Nat} (h : ∀ n, t n = a) :
    BigO t constant :=
  ⟨a, 0, fun n _ => by simp [constant, h]⟩

theorem linear_recurrence {t : Cost} {k : Nat}
    (h : ∀ n ≥ 1, t (n+1) = t n + k) : BigO t linear := by
  refine ⟨t 1 + k, 1, fun n hn => ?_⟩
  unfold linear
  induction hn with
  | refl => simp
  | @step n hn ih => rw [h n hn, Nat.mul_succ]; omega

theorem quadratic_recurrence {t : Cost}
    (h : ∀ n ≥ 1, t (n+1) = t n + n) : BigO t quadratic := by
  have bound (n : Nat) (hn : 1 ≤ n) : t n ≤ t 1 + n*n := by
    induction hn with
    | refl => omega
    | @step n hn ih => rw [h n hn, Nat.succ_mul, Nat.mul_succ]; omega
  refine ⟨t 1 + 1, 1, fun n hn => ?_⟩
  rw [quadratic, Nat.pow_two, Nat.succ_mul]
  exact Nat.le_trans (bound n hn)
    (Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (Nat.mul_pos hn hn)) _)

theorem exponential_recurrence {t : Cost} {k : Nat}
    (h : ∀ n, t (n+1) = 2*t n + k) : BigO t (exponential 2) := by
  have aux (n : Nat) : t n + k = (t 0 + k) * 2^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [h n, Nat.pow_succ, ← Nat.mul_assoc, ← ih]; omega
  exact ⟨t 0+k, 0, fun n _ => by rw [exponential, ← aux]; exact Nat.le_add_right _ _⟩

theorem logarithmic_recurrence {t : Cost} {k : Nat}
    (h : ∀ n ≥ 2, t n = t (n/2) + k) : BigO t logarithmic := by
  have exactCost (n : Nat) (hn : 1 ≤ n) : t n = t 1 + k * n.log2 := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      rw [Nat.log2_def]
      split
      · next h2 =>
        rw [h n h2, ih (n/2) (Nat.div_lt_self hn (by decide)) (by omega), Nat.mul_succ,
          Nat.add_assoc]
      · rw [show n = 1 by omega, Nat.mul_zero, Nat.add_zero]
  refine ⟨t 1 + k, 2, fun n hn => ?_⟩
  rw [exactCost n (by omega), logarithmic, Nat.add_mul]
  exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ ((Nat.le_log2 (by omega)).mpr hn)) _

theorem mergeSort_recurrence {t : Cost}
    (h : ∀ n ≥ 2, t n = 2*t (n/2) + n) : BigO t linearithmic := by
  have bound (n : Nat) (hn : 1 ≤ n) : t n ≤ n * (t 1 + n.log2) := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      rw [Nat.log2_def]
      split
      · next h2 =>
        rw [h n h2, ← Nat.add_assoc, Nat.mul_succ]
        apply Nat.add_le_add_right
        exact Nat.le_trans (Nat.mul_le_mul_left 2
          (ih (n/2) (Nat.div_lt_self hn (by decide)) (by omega)))
          (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by omega))
      · simp [show n = 1 by omega]
  refine ⟨t 1 + 1, 2, fun n hn => ?_⟩
  apply Nat.le_trans (bound n (by omega))
  rw [linearithmic, Nat.mul_left_comm, Nat.succ_mul]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (Nat.le_mul_of_pos_right _ ((Nat.le_log2 (by omega)).mpr hn)) _)

/-! ## 9.2. Master theorem, first family: subtract a fixed step

The parameters are natural numbers, so the case a < 1 is exactly a = 0.
The recurrence is stated at n+c to avoid truncated subtraction.
-/

namespace Master

variable {t : Cost} {a b c k : Nat}

def Subtractive (t : Cost) (a b c k : Nat) : Prop :=
  ∀ n, t (n+c) = a * t n + b * (n+c)^k

theorem finite_bound (f : Cost) (c : Nat) : ∃ m, ∀ n < c, f n ≤ m := by
  induction c with
  | zero => exact ⟨0, by intros; omega⟩
  | succ c ih =>
    obtain ⟨m, hm⟩ := ih
    refine ⟨max m (f c), fun n hn => ?_⟩
    by_cases h : n = c
    · subst n; exact Nat.le_max_right _ _
    · exact Nat.le_trans (hm n (by omega)) (Nat.le_max_left _ _)

/-- Bound the finite difference of a power by the endpoint derivative. -/
theorem power_step (n c k : Nat) :
    (n+c)^(k+1) ≤ n^(k+1) + (k+1)*c*(n+c)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      _ = (n+c)^ (k+1) * n + c * (n+c)^(k+1) := by
        rw [Nat.pow_succ, Nat.mul_add, Nat.mul_comm _ c]
      _ ≤ (n^(k+1) + (k+1)*c*(n+c)^k) * n + c * (n+c)^(k+1) :=
        Nat.add_le_add_right (Nat.mul_le_mul_right n ih) _
      _ ≤ n^(k+1) * n + (k+1)*c*(n+c)^k*(n+c) + c*(n+c)^(k+1) := by
        rw [Nat.add_mul]
        exact Nat.add_le_add_right (Nat.add_le_add_left
          (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) _) _
      _ = _ := by
        rw [Nat.pow_succ n (k+1), Nat.mul_assoc ((k+1)*c), ← Nat.pow_succ (n+c) k,
          Nat.succ_mul (k+1) c, Nat.add_mul ((k+1)*c) c, Nat.add_assoc]

theorem subtract_less (h : Subtractive t a b c k) (ha : a < 1) (hb : 0 < b) :
    Theta t (fun n => n^k) := by
  have he (n : Nat) (hn : c ≤ n) : t n = b * n^k := by
    have e := h (n-c)
    rwa [Nat.sub_add_cancel hn, show a = 0 by omega, Nat.zero_mul, Nat.zero_add] at e
  exact ⟨⟨b, c, fun n hn => Nat.le_of_eq (he n hn)⟩,
    ⟨1, c, fun n hn => by rw [Nat.one_mul, he n hn]; exact Nat.le_mul_of_pos_left _ hb⟩⟩

theorem subtract_equal (h : Subtractive t 1 b c k) (hb : 0 < b) (hc : 0 < c)
    (base : ∀ n < c, 0 < t n) : Theta t (fun n => n^(k+1)) := by
  obtain ⟨m, hm⟩ := finite_bound t c
  let d := c^(k+1) + (k+1)*c
  have bounds (n : Nat) : t n ≤ m + b*n^(k+1) ∧ n^(k+1) ≤ d * t n := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases small : n < c
      · refine ⟨Nat.le_trans (hm n small) (Nat.le_add_right _ _), ?_⟩
        exact Nat.le_trans (Nat.pow_le_pow_left (Nat.le_of_lt small) _)
          (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_right d (base n small)))
      let x := n-c
      have ex : x+c = n := Nat.sub_add_cancel (by omega)
      obtain ⟨hu, hl⟩ := ih x (by omega)
      have recn := h x
      rw [ex, Nat.one_mul] at recn
      rw [recn]
      constructor
      · have step : x^(k+1) + n^k ≤ n^(k+1) := by
          rw [Nat.pow_succ, Nat.pow_succ]
          calc
            _ ≤ n^k * x + n^k :=
              Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) k)) _
            _ = n^k * (x+1) := (Nat.mul_succ _ _).symm
            _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
        apply Nat.le_trans (Nat.add_le_add_right hu _)
        rw [Nat.add_assoc, ← Nat.mul_add]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left b step) _
      · have step := power_step x c k
        rw [ex] at step
        apply Nat.le_trans step
        rw [Nat.mul_add]
        apply Nat.add_le_add hl
        exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
          (Nat.mul_le_mul_left d (Nat.le_mul_of_pos_left _ hb))
  refine ⟨⟨m+b, 1, fun n hn => ?_⟩, ⟨d, 0, fun n _ => (bounds n).2⟩⟩
  rw [Nat.add_mul]
  exact Nat.le_trans (bounds n).1
    (Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (Nat.pow_pos hn)) _)

/-- A polynomial potential pays for all future additive terms after one step. -/
def reserve (c n : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => n^(k+1) + (2*((k+1)*c)) * reserve c n k

theorem reserve_step (n c k : Nat) :
    reserve c (n+c) k + (n+c)^k ≤ 2 * reserve c n k := by
  induction k with
  | zero => simp [reserve]
  | succ k ih =>
    rw [reserve, reserve]
    have h := Nat.mul_le_mul_left 2 (power_step n c k)
    rw [Nat.mul_add, ← Nat.mul_assoc 2] at h
    have q := Nat.mul_le_mul_left (2*((k+1)*c)) ih
    rw [Nat.mul_add, Nat.mul_left_comm _ 2] at q
    rw [Nat.mul_add]
    omega

theorem subtract_greater (h : Subtractive t a b c k) (ha : 1 < a) (hc : 0 < c)
    (base : ∀ n < c, 0 < t n) : Theta t (fun n => a^(n/c)) := by
  obtain ⟨m, hm⟩ := finite_bound (fun n => t n + b * reserve c n k) c
  have bounds (n : Nat) : t n + b * reserve c n k ≤ m * a^(n/c) ∧ a^(n/c) ≤ t n := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases small : n < c
      · rw [Nat.div_eq_of_lt small, Nat.pow_zero, Nat.mul_one]
        exact ⟨hm n small, base n small⟩
      let x := n-c
      have ex : x+c = n := Nat.sub_add_cancel (by omega)
      obtain ⟨hu, hl⟩ := ih x (by omega)
      rw [← ex, h x, show (x+c)/c = x/c+1 by
        simpa using Nat.add_mul_div_left x 1 hc, Nat.pow_succ]
      constructor
      · have hz := Nat.le_trans (reserve_step x c k) (Nat.mul_le_mul_right _ ha)
        rw [Nat.add_assoc, ← Nat.mul_add, Nat.add_comm ((x+c)^k)]
        apply Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left b hz) _)
        rw [Nat.mul_left_comm b a, ← Nat.mul_add, ← Nat.mul_assoc m,
          Nat.mul_comm _ a]
        exact Nat.mul_le_mul_left _ hu
      · rw [Nat.mul_comm]
        exact Nat.le_trans (Nat.mul_le_mul_left _ hl) (Nat.le_add_right _ _)
  exact ⟨⟨m, 0, fun n _ => Nat.le_trans (Nat.le_add_right _ _) (bounds n).1⟩,
    ⟨1, 0, fun n _ => by rw [Nat.one_mul]; exact (bounds n).2⟩⟩

end Master

/-! ## 9.2. Master theorem, second family: divide by a fixed base

For c ≥ 2 and n ≥ 1, depth c n is the floor of log base c of n.
We allow all input sizes, with floor division. At n = c^j the exponential
a^(depth c n) is exactly a^j, the usual n^(log base c of a).
-/

namespace Master

variable {t : Cost} {a b c k : Nat}

def Divide (t : Cost) (a b c k : Nat) : Prop :=
  ∀ n ≥ c, t n = a * t (n/c) + b * n^k

def depth (c n : Nat) : Nat :=
  if _h : 2 ≤ c ∧ c ≤ n then depth c (n/c) + 1 else 0
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by omega)

theorem depth_bounds (hc : 2 ≤ c) (n : Nat) (hn : 0 < n) :
    c^(depth c n) ≤ n ∧ n < c^(depth c n + 1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [depth]
    split
    · next h =>
      have hp : 0 < c := by omega
      obtain ⟨hl, hu⟩ := ih (n/c) (Nat.div_lt_self hn hc)
        ((Nat.le_div_iff_mul_le hp).mpr (by simpa using h.2))
      exact ⟨by rw [Nat.pow_succ]; exact (Nat.le_div_iff_mul_le hp).mp hl,
             by rw [Nat.pow_succ c (depth c (n/c)+1)]; exact (Nat.div_lt_iff_lt_mul hp).mp hu⟩
    · simp; omega

theorem depth_pow (hc : 2 ≤ c) (j : Nat) : depth c (c^j) = j := by
  obtain ⟨lo, hi⟩ := depth_bounds hc _ (Nat.pow_pos (by omega : 0 < c) (n := j))
  apply Nat.le_antisymm
  · exact Nat.le_of_not_gt fun h => Nat.not_lt_of_ge lo (Nat.pow_lt_pow_right hc h)
  · exact Nat.le_of_not_gt fun h => Nat.not_lt_of_ge
      (Nat.pow_le_pow_right (by omega : 0 < c) (Nat.succ_le_of_lt h)) hi

theorem depth_logarithmic (hc : 2 ≤ c) : Theta (depth c) logarithmic := by
  constructor
  · refine ⟨1, 1, fun n hn => ?_⟩
    rw [Nat.one_mul]
    exact (Nat.le_log2 (by omega)).mpr
      (Nat.le_trans (Nat.pow_le_pow_left hc _) (depth_bounds hc n hn).1)
  · refine ⟨2*c, c, fun n hn => ?_⟩
    have hu := (depth_bounds hc n (by omega)).2
    have hlt := Nat.lt_of_lt_of_le hu
      (Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_two_pow_self (n := c))) _)
    rw [← Nat.pow_mul] at hlt
    have q := (Nat.log2_lt (by omega : n ≠ 0)).mpr hlt
    have hd : 1 ≤ depth c n := by rw [depth, dif_pos ⟨hc, hn⟩]; omega
    unfold logarithmic
    rw [Nat.mul_assoc]
    have := Nat.mul_le_mul_left c (by omega : depth c n + 1 ≤ depth c n + depth c n)
    exact Nat.le_trans (Nat.le_of_lt q) (by rw [Nat.mul_add c (depth c n) (depth c n)] at this; rw [Nat.two_mul]; exact this)

theorem toll_bounds (hc : 2 ≤ c) (k n : Nat) (hn : 0 < n) :
    (c^k)^(depth c n) ≤ n^k ∧ n^k ≤ c^k * (c^k)^(depth c n) := by
  obtain ⟨lo, hi⟩ := depth_bounds hc n hn
  have p := Nat.pow_le_pow_left lo k
  have q := Nat.pow_le_pow_left (Nat.le_of_lt hi) k
  rw [← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul] at p
  rw [← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul, Nat.pow_succ, Nat.mul_comm] at q
  exact ⟨p,q⟩

theorem divide_less (h : Divide t a b c k) (hc : 2 ≤ c) (hb : 0 < b)
    (ha : a < c^k) : Theta t (fun n => n^k) := by
  obtain ⟨m, hm⟩ := finite_bound t c
  let r := c^k
  let d := m + b*r*r
  have aux (n : Nat) (hn : 0 < n) : t n ≤ d * r^(depth c n) := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases small : n < c
      · rw [depth, dif_neg (by omega), Nat.pow_zero, Nat.mul_one]
        exact Nat.le_trans (hm n small) (Nat.le_add_right _ _)
      have hd : depth c n = depth c (n/c)+1 := by rw [depth, dif_pos (by omega)]
      have prev := ih (n/c) (Nat.div_lt_self hn hc)
        ((Nat.le_div_iff_mul_le (by omega : 0 < c)).mpr (by simp; omega))
      have ht := (toll_bounds hc k n hn).2
      change n^k ≤ r * r^(depth c n) at ht
      rw [hd, Nat.pow_succ] at ht
      rw [h n (by omega), hd, Nat.pow_succ]
      have hd' : b*r*r ≤ d := Nat.le_add_left _ _
      calc
        _ ≤ a * (d * r^depth c (n/c)) + b * (r * (r^depth c (n/c) * r)) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ prev) (Nat.mul_le_mul_left _ ht)
        _ = (a*d + b*r*r) * r^depth c (n/c) := by rw [Nat.add_mul (a*d) (b*r*r)]; congr 1 <;> ac_rfl
        _ ≤ ((a+1)*d) * r^depth c (n/c) :=
          Nat.mul_le_mul_right _ (by rw [Nat.succ_mul]; exact Nat.add_le_add_left hd' _)
        _ ≤ (r*d) * r^depth c (n/c) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ha)
        _ = _ := by ac_rfl
  refine ⟨⟨d, 1, fun n hn => Nat.le_trans (aux n hn)
    (Nat.mul_le_mul_left _ (toll_bounds hc k n hn).1)⟩, ⟨1, c, fun n hn => ?_⟩⟩
  rw [Nat.one_mul, h n hn]
  exact Nat.le_trans (Nat.le_mul_of_pos_left _ hb) (Nat.le_add_left _ _)

theorem divide_equal (h : Divide t (c^k) b c k) (hc : 2 ≤ c) (hb : 0 < b) :
    Theta t (fun n => n^k * depth c n) := by
  obtain ⟨m, hm⟩ := finite_bound t c
  let r := c^k
  have aux (n : Nat) (hn : 0 < n) :
      r^(depth c n) * depth c n ≤ t n ∧ t n ≤ r^(depth c n) * (m+b*r*depth c n) := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases small : n < c
      · rw [depth, dif_neg (by omega), Nat.pow_zero]
        simpa using hm n small
      have hd : depth c n = depth c (n/c)+1 := by rw [depth, dif_pos (by omega)]
      obtain ⟨lo,hi⟩ := ih (n/c) (Nat.div_lt_self hn hc)
        ((Nat.le_div_iff_mul_le (by omega : 0 < c)).mpr (by simp; omega))
      have ht : r^(depth c n) ≤ n^k ∧ n^k ≤ r * r^(depth c n) := toll_bounds hc k n hn
      rw [hd, Nat.pow_succ] at ht
      rw [h n (by omega), hd, Nat.pow_succ]
      constructor
      · rw [Nat.mul_succ]
        exact Nat.add_le_add
          (by rw [Nat.mul_comm _ r, Nat.mul_assoc]; exact Nat.mul_le_mul_left r lo)
          (Nat.le_trans ht.1 (Nat.le_mul_of_pos_left _ hb))
      · apply Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left r hi) (Nat.mul_le_mul_left b ht.2))
        rw [Nat.mul_succ, ← Nat.add_assoc, Nat.mul_add (r^_ * r)]
        exact Nat.le_of_eq (by congr 1 <;> ac_rfl)
  constructor
  · refine ⟨m + b*r, c, fun n hn => ?_⟩
    have hn' : 0 < n := by omega
    have hd : 1 ≤ depth c n := by rw [depth, dif_pos ⟨hc, hn⟩]; omega
    apply Nat.le_trans (aux n hn').2
    rw [Nat.mul_left_comm (m+b*r), Nat.add_mul]
    exact Nat.mul_le_mul (toll_bounds hc k n hn').1
      (Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hd) _)
  · refine ⟨r, 1, fun n hn => ?_⟩
    exact Nat.le_trans (Nat.mul_le_mul_right _ (toll_bounds hc k n hn).2)
      (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (aux n hn).1)

theorem divide_greater (h : Divide t a b c k) (hc : 2 ≤ c)
    (base : ∀ n < c, 0 < n → 0 < t n) (ha : c^k < a) :
    Theta t (fun n => a^(depth c n)) := by
  obtain ⟨m, hm⟩ := finite_bound t c
  let r := c^k
  let d := b*r*r
  have aux (n : Nat) (hn : 0 < n) :
      t n + d * r^(depth c n) ≤ (m+d) * a^(depth c n) ∧ a^(depth c n) ≤ t n := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases small : n < c
      · rw [depth, dif_neg (by omega), Nat.pow_zero, Nat.pow_zero, Nat.mul_one, Nat.mul_one]
        exact ⟨Nat.add_le_add_right (hm n small) _, base n small hn⟩
      have hd : depth c n = depth c (n/c)+1 := by rw [depth, dif_pos (by omega)]
      obtain ⟨upper,lower⟩ := ih (n/c) (Nat.div_lt_self hn hc)
        ((Nat.le_div_iff_mul_le (by omega : 0 < c)).mpr (by simp; omega))
      have ht : n^k ≤ r * r^(depth c n) := (toll_bounds hc k n hn).2
      rw [hd, Nat.pow_succ] at ht
      rw [h n (by omega), hd, Nat.pow_succ, Nat.pow_succ]
      constructor
      · rw [Nat.add_assoc]
        have e : b*n^k + d*(r^depth c (n/c)*r) ≤ a * (d * r^depth c (n/c)) := by
          apply Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left b ht) _)
          apply Nat.le_trans _ (Nat.mul_le_mul_right _ (show r+1 ≤ a from ha))
          rw [Nat.succ_mul, Nat.add_comm]
          unfold d
          exact Nat.le_of_eq (by congr 1 <;> ac_rfl)
        apply Nat.le_trans (Nat.add_le_add_left e _)
        rw [← Nat.mul_add, ← Nat.mul_assoc (m+d), Nat.mul_comm _ a]
        exact Nat.mul_le_mul_left _ upper
      · rw [Nat.mul_comm]
        exact Nat.le_trans (Nat.mul_le_mul_left _ lower) (Nat.le_add_right _ _)
  exact ⟨⟨m+d, 1, fun n hn => Nat.le_trans (Nat.le_add_right _ _) (aux n hn).1⟩,
    ⟨1, 1, fun n hn => by rw [Nat.one_mul]; exact (aux n hn).2⟩⟩

end Master
end Topic28

namespace Topic28

/-! ## 2.4. Doubling results

The input 100 example in the notes rounds real-valued predictions. For a
strict integer budget the last feasible n can differ. The exact test for
n log n ≤ 2 · 100 log 100 compares n^n with 100^200 for n ≥ 1.
-/

theorem doubled_input (n : Nat) (hn : 0 < n) :
    logarithmic (2*n) = logarithmic n + 1 ∧
    linear (2*n) = 2 * linear n ∧
    linearithmic (2*n) = 2 * (linearithmic n + n) ∧
    quadratic (2*n) = 4 * quadratic n ∧
    cubic (2*n) = 8 * cubic n ∧
    exponential 2 (2*n) = exponential 2 n * exponential 2 n := by
  refine ⟨Nat.log2_two_mul (by omega), rfl, ?_, Nat.mul_pow _ _ 2, Nat.mul_pow _ _ 3, ?_⟩
  · rw [linearithmic, Nat.log2_two_mul (by omega), Nat.mul_assoc, Nat.mul_succ, linearithmic]
  · rw [exponential, Nat.two_mul, Nat.pow_add]; rfl

theorem doubled_budget_at_100 :
    177^177 ≤ (100:Nat)^200 ∧ 100^200 < (178:Nat)^178 ∧
    141^2 ≤ (2:Nat)*100^2 ∧ 2*100^2 < (142:Nat)^2 ∧
    125^3 ≤ (2:Nat)*100^3 ∧ 2*100^3 < (126:Nat)^3 ∧
    2^101 = 2*(2:Nat)^100 ∧ 2^102 > 2*(2:Nat)^100 := by decide

end Topic28
