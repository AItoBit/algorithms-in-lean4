import Drawing

open Topic25 Topic25.Picture

example (ps : Path) : (closePath ps).getLast? = ps.head? := closePath_endpoints ps
example (xs ys : List Float) (f : Float → Float → Picture) :
    (grid xs ys f).length = xs.length * ys.length := grid_length xs ys f
example (f : Float → Float) (xs : List Float) :
    (plotPath f xs).map Prod.snd = xs.map f := plot_ordinates f xs
example (s : String) : '<' ∉ (Svg.escape s).toList := Svg.escape_no_open s
example (p q : List Picture) :
    Svg.render (pictures (p ++ q)) = Svg.render (pictures p) ++ Svg.render (pictures q) :=
  Svg.layers_append p q

#print axioms Color.dark_alpha
#print axioms closePath_endpoints
#print axioms closePath_length
#print axioms rectangle_sizes
#print axioms steps_length
#print axioms grid_length
#print axioms plot_abscissas
#print axioms plot_ordinates
#print axioms parabola_samples
#print axioms Svg.encoded_no_open
#print axioms Svg.escape_no_open
#print axioms Svg.layers_append
#print axioms Svg.layers_flatten
#print axioms Svg.layers_singleton
#print axioms Gallery.gallery_count
