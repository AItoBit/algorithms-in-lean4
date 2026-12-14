import Complexity

open Topic28

example (n : Nat) : sum n = n * (n+1) / 2 := sum_eq_formula n
example : BigO sumCost linear := sum_linear
example : BigO formulaCost constant := formula_constant
example : BigO nestedCost quadratic := nested_quadratic
example : BigO heronCost (exponential 2) := heron_exponential
example (x : Int) (n : Nat) : power x n = x^n := power_correct x n
example : BigO powerCost logarithmic := power_logarithmic
example {α : Type} (xs : List α) : reverseSlow xs = reverseFast xs := reversals_agree xs
example : BigO slowCost quadratic := reverseSlow_quadratic
example : BigO fastCost linear := reverseFast_linear

variable {t : Cost} {a b c k : Nat}

example (recurrence : ∀ n, t (n+c) = a*t n + b*(n+c)^k)
    (ha : a < 1) (hb : 0 < b) : Theta t (fun n => n^k) :=
  Master.subtract_less recurrence ha hb

example (recurrence : ∀ n, t (n+c) = 1*t n + b*(n+c)^k)
    (hb : 0 < b) (hc : 0 < c) (base : ∀ n < c, 0 < t n) :
    Theta t (fun n => n^(k+1)) :=
  Master.subtract_equal recurrence hb hc base

example (recurrence : ∀ n, t (n+c) = a*t n + b*(n+c)^k)
    (ha : 1 < a) (hc : 0 < c) (base : ∀ n < c, 0 < t n) :
    Theta t (fun n => a^(n/c)) :=
  Master.subtract_greater recurrence ha hc base

example (recurrence : ∀ n ≥ c, t n = a*t (n/c) + b*n^k)
    (hc : 2 ≤ c) (hb : 0 < b) (ha : a < c^k) : Theta t (fun n => n^k) :=
  Master.divide_less recurrence hc hb ha

example (recurrence : ∀ n ≥ c, t n = c^k*t (n/c) + b*n^k)
    (hc : 2 ≤ c) (hb : 0 < b) : Theta t (fun n => n^k * Master.depth c n) :=
  Master.divide_equal recurrence hc hb

example (recurrence : ∀ n ≥ c, t n = a*t (n/c) + b*n^k)
    (hc : 2 ≤ c) (base : ∀ n < c, 0 < n → 0 < t n) (ha : c^k < a) :
    Theta t (fun n => a^(Master.depth c n)) :=
  Master.divide_greater recurrence hc base ha

#print axioms Topic28.BigO.of_le
#print axioms Topic28.BigO.refl
#print axioms Topic28.BigO.trans
#print axioms Topic28.BigO.add_same
#print axioms Topic28.BigO.add
#print axioms Topic28.BigO.mul
#print axioms Topic28.BigO.scale
#print axioms Topic28.BigO.pow
#print axioms Topic28.BigO.sum_max
#print axioms Topic28.BigO.scale_equiv
#print axioms Topic28.BigO.classes_equal
#print axioms Topic28.BigO.bounded_ratios
#print axioms Topic28.polynomial_order
#print axioms Topic28.constant_lt_log
#print axioms Topic28.square_le_two_pow
#print axioms Topic28.log_lt_linear
#print axioms Topic28.SlowerGrowth.times_n
#print axioms Topic28.linear_lt_linearithmic
#print axioms Topic28.linearithmic_lt_quadratic
#print axioms Topic28.linear_lt_quadratic
#print axioms Topic28.quadratic_lt_cubic
#print axioms Topic28.fourth_le_two_pow
#print axioms Topic28.cubic_lt_exponential
#print axioms Topic28.two_pow_lt_three_pow
#print axioms Topic28.twice_sum
#print axioms Topic28.sum_eq_formula
#print axioms Topic28.six_sumOfSums
#print axioms Topic28.sumCost_exact
#print axioms Topic28.sum_linear
#print axioms Topic28.formula_constant
#print axioms Topic28.nestedCost_exact
#print axioms Topic28.nestedCost_bound
#print axioms Topic28.nested_quadratic
#print axioms Topic28.heron_eq_shared
#print axioms Topic28.heronCost_exact
#print axioms Topic28.heron_exponential
#print axioms Topic28.square_power
#print axioms Topic28.power_correct
#print axioms Topic28.powerCost_exact
#print axioms Topic28.power_logarithmic
#print axioms Topic28.reverseSlow_correct
#print axioms Topic28.reverseAux_correct
#print axioms Topic28.reverseFast_correct
#print axioms Topic28.reversals_agree
#print axioms Topic28.slowCost_exact
#print axioms Topic28.fastCost_exact
#print axioms Topic28.reverseSlow_quadratic
#print axioms Topic28.reverseFast_linear
#print axioms Topic28.constant_recurrence
#print axioms Topic28.linear_recurrence
#print axioms Topic28.quadratic_recurrence
#print axioms Topic28.exponential_recurrence
#print axioms Topic28.logarithmic_recurrence
#print axioms Topic28.mergeSort_recurrence
#print axioms Topic28.Master.finite_bound
#print axioms Topic28.Master.power_step
#print axioms Topic28.Master.subtract_less
#print axioms Topic28.Master.subtract_equal
#print axioms Topic28.Master.reserve_step
#print axioms Topic28.Master.subtract_greater
#print axioms Topic28.Master.depth_bounds
#print axioms Topic28.Master.depth_pow
#print axioms Topic28.Master.depth_logarithmic
#print axioms Topic28.Master.toll_bounds
#print axioms Topic28.Master.divide_less
#print axioms Topic28.Master.divide_equal
#print axioms Topic28.Master.divide_greater
#print axioms Topic28.doubled_input
#print axioms Topic28.doubled_budget_at_100
