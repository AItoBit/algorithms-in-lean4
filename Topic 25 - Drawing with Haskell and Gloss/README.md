# Topic 25 · Drawing with Haskell and Gloss

[Functional Programming with Haskell — Topic 25 lecture notes (in Spanish)](https://jaalonso.github.io/materias/PFconHaskell/temas/tema-25.html)

A drawing is a Lean value. Build it from shapes, combine layers with `pictures`, apply transformations, then call `Svg.display` to produce a self-contained SVG.

The **30 drawings** progress from a line, polygon and text to layered squares, arcs, sectors, grids and a sampled parabola. The final two scenes assemble an elephant and a dinner plate from simpler shapes. Compare `redOnGreen` with `greenOnRed` to see why layer order matters.

## Open the gallery

Download [gallery.html](gallery.html) or open the copy in a local checkout. The file runs offline in a browser. To regenerate it from this directory, run `lake exe drawing_tests --gallery`.

## What Lean checks

The proofs cover path closure, rectangle vertex counts, sampling, grid sizes, the alpha channel when darkening a color, escaping of the XML opening delimiter and the order in which the renderer combines layers. `Gallery.gallery_count` checks the total number of examples.

The SVG renderer uses browser fonts and retains the original Spanish text within the drawings. Three patterns have taller viewports to show the outer rows. The proofs concern the picture data and its serialization. Pixel appearance depends on the viewer.

## Run the examples and check the proofs

From this folder, with Lean 4.24.0 and Lake installed, run

```sh
lake build
lake exe drawing_tests
lake env lean Audit.lean
```

[Drawing.lean](Drawing.lean) uses the Lean distribution without external packages. [Tests.lean](Tests.lean) contains executable examples and 100 reproducible cases (seed 25). [Audit.lean](Audit.lean) checks the theorem signatures and prints their axiom dependencies.

## Source

Adapted in Lean 4 from [José A. Alonso Jiménez, *Programación funcional con Haskell*, Tema 25](https://jaalonso.github.io/materias/PFconHaskell/temas/tema-25.html). The original lecture notes are available in Spanish.
