import Animations

open Topic27

example (s : Scene) (t : Float) : (s.frame t).count .references = 0 :=
  s.frame_closed t
example (n : Nat) : (Picture.expand (treeLayers n)).count .boxes + 1 = 2 ^ n :=
  tree_size n
example (n : Nat) : 2 * (Picture.expand (clockLayers n)).count .circles + 3 = 3 ^ (n + 1) :=
  clock_size n
example (t : Float) : (tree.frame t).count .boxes = 130 := tree_frame_boxes t
example (t : Float) : (clockFractal.frame t).count .circles = 363 := fractal_frame_circles t

#print axioms Picture.count_map
#print axioms Picture.count_plug
#print axioms Picture.references_plug
#print axioms Picture.references_expand
#print axioms Scene.count_frame
#print axioms Scene.frame_closed
#print axioms tree_size
#print axioms clock_size
#print axioms seven_scenes
#print axioms tree_frame_boxes
#print axioms fractal_frame_circles
