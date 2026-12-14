import Fractals

open Topic26

variable (n : Nat)

example : 4 * (tree n).count + 1 = 5 ^ (n + 1) := tree_count n
example : (coloredTree n).count = (tree n).count := coloredTree_count n
example : (koch n).count = 4 ^ n := koch_count n
example : (snowflake n).count = 3 * 4 ^ n := snowflake_count n
example : (sierpinski n).count = 3 ^ n := sierpinski_count n
example : (dragon n).count = 2 ^ n := dragon_count n

#print axioms tree_one
#print axioms tree_two
#print axioms grow_step
#print axioms grow_count
#print axioms tree_count
#print axioms coloredTree_count
#print axioms koch_count
#print axioms snowflake_count
#print axioms sierpinski_count
#print axioms dragon_count
