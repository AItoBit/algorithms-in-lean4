import Polynomials

open Topic21

private def p₁ := Poly.cons 4 3 (Poly.cons 2 (-5) (Poly.term 0 3))
private def p₂ := Poly.cons 5 1 (Poly.cons 2 5 (Poly.term 1 4))
private def p₃ := Poly.cons 4 6 (Poly.term 1 2)
private def t := Poly.term 1 4

#guard toString Poly.zero == "0"
#guard toString p₁ == "3*x^4 + -5*x^2 + 3"
#guard toString p₂ == "x^5 + 5*x^2 + 4*x"
#guard toString p₃ == "6*x^4 + 2*x"
#guard toString t == "4*x"
#guard p₃.degree == 4 && p₃.lead == 6
#guard toString p₃.rest == "2*x"
#guard toString p₂.rest == "5*x^2 + 4*x"
#guard toString (Poly.cons 3 0 p₂) == toString p₂
#guard toString (Poly.cons 6 7 p₂) == "7*x^6 + x^5 + 5*x^2 + 4*x"
#guard toString (Poly.cons 4 7 p₂) == "x^5 + 7*x^4 + 5*x^2 + 4*x"
#guard toString (Poly.cons 5 7 p₂) == "8*x^5 + 5*x^2 + 4*x"
#guard toString (Poly.cons 5 (-1) p₂) == toString p₂.rest
#guard (Poly.cons 3 (-2) (Poly.term 3 2)).isZero
#guard (Poly.term 0 4).rest.isZero
#guard (dense.encode Poly.zero).data == []
#guard (sparse.encode Poly.zero).data == []

/- The dense example in §2.2 prints −2 where the polynomial specifies −5. -/
private def p := Poly.cons 4 6 (Poly.cons 2 (-5) (Poly.cons 1 4 (Poly.term 0 (-7))))
#guard (dense.encode p).data == [6,0,-5,4,-7]
#guard (sparse.encode p).data == [(4,6),(2,-5),(1,4),(0,-7)]
#guard (algebraic.encode p).data.pairs == (sparse.encode p).data
#guard (dense.ops.rest (dense.encode p)).data == [-5,4,-7]
#guard (sparse.ops.cons 2 5 (sparse.encode p)).data == [(4,6),(1,4),(0,-7)]

#guard toString (Poly.term 2 5) == "5*x^2"
#guard toString p₂.leadingTerm == "x^5"
#guard toString (p₁.add p₂) == "x^5 + 3*x^4 + 4*x + 3"
#guard toString (Poly.mulByTerm t p₂) == "4*x^6 + 20*x^3 + 16*x^2"
#guard toString (p₁.mul p₂) == "3*x^9 + -5*x^7 + 15*x^6 + 15*x^5 + -25*x^4 + -20*x^3 + 15*x^2 + 12*x"
#guard toString Poly.one == "1"
#guard p₁.eval 0 == 3 && p₁.eval 1 == 1 && p₁.eval (-2) == 31
#guard !(p₃.isRoot 1) && p₃.isRoot 0
#guard toString p₂.derivative == "5*x^4 + 10*x + 4"
#guard (Poly.term 0 9).derivative.isZero

/-- Draw the same exponent and coefficient ranges as §3.2. Fuel ensures
termination even if none of the random exponents is 0 or 1. -/
private def generate : Nat → IO Poly
  | 0 => pure Poly.zero
  | fuel+1 => do
    let n ← IO.rand 0 10
    let b := Int.ofNat (← IO.rand 0 20) - 10
    let tail ← if n / 2 == 0 then pure Poly.zero else generate fuel
    return Poly.cons n b tail

private def check {R : Type} [DecidableEq R] (c : Codec R) (u v w : Poly)
    (n : Nat) (b x : Int) : Bool :=
  let a := c.encode u
  let d := c.encode v
  let e := c.encode w
  let o := c.ops
  let bigger := o.cons n b a
  let same := fun (s t : Encoded c) => decide (s.data = t.data)
  o.isZero o.zero && !o.isZero bigger &&
  same (o.cons (o.degree a) (o.lead a) (o.rest a)) a &&
  o.degree bigger == n && o.lead bigger == b && same (o.rest bigger) a &&
  same (c.add o.zero a) a && same (c.add a d) (c.add d a) &&
  same (c.mul a d) (c.mul d a) &&
  same (c.mul a (c.add d e)) (c.add (c.mul a d) (c.mul a e)) &&
  same (c.mul a c.one) a &&
  same (c.derivative (c.add a d)) (c.add (c.derivative a) (c.derivative d)) &&
  c.eval (c.mul a d) x == u.eval x * v.eval x &&
  c.eval (c.add a d) x == u.eval x + v.eval x

def main : IO Unit := do
  IO.setRandSeed 21
  for i in [:100] do
    let u ← generate 40
    let v ← generate 40
    let w ← generate 40
    let n := u.degree + (← IO.rand 1 5)
    let k := Int.ofNat (← IO.rand 1 10)
    let b := if i % 2 == 0 then k else -k
    let x := Int.ofNat (← IO.rand 0 10) - 5
    unless check algebraic u v w n b x && check dense u v w n b x &&
        check sparse u v w n b x do
      throw <| IO.userError s!"Case {i} failed for {u}, {v}, {w}, n={n}, b={b}, x={x}"
  IO.println s!"({p₁}) * ({p₂}) = {p₁.mul p₂}"
  IO.println "Passed 100 cases for all three polynomial representations (seed 21)."
