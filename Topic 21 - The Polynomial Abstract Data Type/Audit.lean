import Polynomials

open Topic21

example : PolyLaws Poly.ops := Poly.laws
example : PolyLaws algebraic.ops := algebraic.laws
example : PolyLaws dense.ops := dense.laws
example : PolyLaws sparse.ops := sparse.laws

variable {R : Type} (c : Codec R) (p q r : Encoded c)
example : c.add c.ops.zero p = p := c.zero_add p
example : c.add p q = c.add q p := c.add_comm p q
example : c.mul p q = c.mul q p := c.mul_comm p q
example : c.mul p (c.add q r) = c.add (c.mul p q) (c.mul p r) := c.mul_add p q r
example : c.mul p c.one = p := c.mul_one p
example : c.derivative (c.add p q) = c.add (c.derivative p) (c.derivative q) :=
  c.derivative_add p q

#print axioms algebraic
#print axioms dense
#print axioms sparse
#print axioms Poly.ext
#print axioms Poly.coeff_normalize
#print axioms Poly.coeff_cons
#print axioms Poly.coeff_rest
#print axioms Poly.isZero_iff
#print axioms Poly.reconstruct
#print axioms Poly.degree_cons
#print axioms Poly.lead_cons
#print axioms Poly.rest_cons
#print axioms Poly.laws
#print axioms Terms.coeff_read_writeBelow
#print axioms Terms.read_write
#print axioms Terms.ofPairs_pairs
#print axioms Dense.length_writeBelow
#print axioms Dense.coeff_read_writeBelow
#print axioms Dense.read_write
#print axioms Codec.decode_encode
#print axioms Codec.encode_decode
#print axioms Codec.laws
#print axioms Poly.coeff_zero
#print axioms Poly.coeff_term
#print axioms Poly.coeff_add
#print axioms Poly.zero_add
#print axioms Poly.add_comm
#print axioms Poly.sumTo_congr
#print axioms Poly.sumTo_zero
#print axioms Poly.sumTo_add
#print axioms Poly.sumTo_shift
#print axioms Poly.sumTo_reverse
#print axioms Poly.coeff_mul
#print axioms Poly.mul_comm
#print axioms Poly.mul_add
#print axioms Poly.mul_one
#print axioms Poly.isRoot_iff
#print axioms Poly.coeff_derivative
#print axioms Poly.derivative_add
#print axioms Codec.zero_add
#print axioms Codec.add_comm
#print axioms Codec.mul_comm
#print axioms Codec.mul_add
#print axioms Codec.mul_one
#print axioms Codec.derivative_add
