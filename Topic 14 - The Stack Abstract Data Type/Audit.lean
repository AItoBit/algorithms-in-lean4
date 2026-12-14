import Stacks

open Topic14

variable {α : Type}

example : StackLaws (Stack.ops (α := α)) := Stack.laws
example : StackLaws (ListStack.ops (α := α)) := ListStack.laws

#print axioms Stack.laws
#print axioms ListStack.laws
#print axioms Stack.top_empty
#print axioms Stack.pop_empty
#print axioms ListStack.top_empty
#print axioms ListStack.pop_empty
#print axioms toStack_toListStack
#print axioms toListStack_toStack
#print axioms convert_empty
#print axioms convert_push
#print axioms convert_top
#print axioms convert_pop
#print axioms convert_isEmpty
#print axioms convert_render
#print axioms convert_ofList
