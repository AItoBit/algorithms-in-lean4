import Graphs

open Topic22

private abbrev G := Graph Nat Int
private abbrev E := Edge Nat Int
private abbrev T := Entry Nat Int

private def vector (o : Orientation) (n : Nat) (es : List E) : G :=
  (AdjacencyVector.create o (interval 1 n) es).view

private def matrix (o : Orientation) (n : Nat) (es : List E) : G :=
  (AdjacencyMatrix.create o (interval 1 n) es).view

private def arcs : List E := [(1,2,12),(1,3,34),(1,5,78),(2,4,55),(2,5,32),
  (3,4,61),(3,5,44),(4,5,93)]

private def bothDirections : List E :=
  [(1,2,12),(1,3,34),(1,5,78),(2,1,12),(2,4,55),(2,5,32),
   (3,1,34),(3,4,61),(3,5,44),(4,2,55),(4,3,61),(4,5,93),
   (5,1,78),(5,2,32),(5,3,44),(5,4,93)]

private def checkInterface (d u : G) : Bool :=
  d.directed && !u.directed &&
    d.adjacent 4 == [5] && u.adjacent 4 == [2,3,5] &&
    d.nodes == [1,2,3,4,5] && u.nodes == [1,2,3,4,5] &&
    d.weight? 1 5 == some 78 && u.weight? 1 5 == some 78 &&
    d.hasEdge 1 5 && !d.hasEdge 5 1 && u.hasEdge 5 1 && !u.hasEdge 4 1 &&
    (u.weight? 4 1).isNone && (d.weight? 5 1).isNone &&
    d.edges == arcs && u.edges == bothDirections

#guard checkInterface (vector .directed 5 arcs) (vector .undirected 5 arcs)
#guard checkInterface (matrix .directed 5 arcs) (matrix .undirected 5 arcs)
#guard (vector .undirected 1 [(1,1,7)]).edges == [(1,1,7)]
#guard (matrix .undirected 1 [(1,1,7)]).edges == [(1,1,7)]
#guard (vector .directed 2 [(1,2,9),(1,2,7)]).weight? 1 2 == some 9
#guard (matrix .directed 2 [(1,2,9),(1,2,7)]).weight? 1 2 == some 7

private def walkEdges : List E :=
  [(1,2,0),(1,3,0),(1,4,0),(3,6,0),(5,4,0),(6,2,0),(6,5,0)]

private def checkTraversal (g : G) : Bool :=
  g.dfs 1 == [1,2,3,6,5,4] && g.dfsAcc 1 == [1,2,3,6,5,4] &&
    g.bfs 1 == [1,2,3,4,6,5] && g.bfs 9 == [] && g.dfs 9 == []

#guard checkTraversal (vector .directed 6 walkEdges)
#guard checkTraversal (matrix .directed 6 walkEdges)
#guard (vector .directed 3 [(1,2,1),(2,1,1),(2,3,1),(3,3,1)]).bfs 1 == [1,2,3]

private def g1 := vector .undirected 5 arcs
private def g2 := vector .undirected 5 [(1,2,13),(1,3,11),(1,5,78),(2,4,12),
  (2,5,32),(3,4,14),(3,5,44),(4,5,93)]
private def g3 := vector .undirected 7 [(1,2,5),(1,3,9),(1,5,15),(1,6,6),
  (2,3,7),(3,4,8),(3,5,7),(4,5,5),(5,6,3),(5,7,9),(6,7,11)]
private def g4 := vector .undirected 7 [(1,2,5),(1,3,9),(1,5,15),(1,6,6),
  (2,3,7),(3,4,8),(3,5,1),(4,5,5),(5,6,3),(5,7,9),(6,7,11)]

private def staged := vector .undirected 7 [(1,2,1),(1,4,4),(2,3,2),(2,4,6),(2,5,4),
  (3,5,5),(3,6,6),(4,5,3),(4,7,4),(5,6,8),(5,7,7),(6,7,3)]

#guard staged.kruskal == some [(4,4,7),(4,1,4),(3,6,7),(3,4,5),(2,2,3),(1,1,2)]
#guard g1.kruskal == some [(55,2,4),(34,1,3),(32,2,5),(12,1,2)]
#guard g2.kruskal == some [(32,2,5),(13,1,2),(12,2,4),(11,1,3)]
#guard g3.kruskal == some [(9,5,7),(7,2,3),(6,1,6),(5,4,5),(5,1,2),(3,5,6)]
#guard g4.kruskal == some [(9,5,7),(6,1,6),(5,4,5),(5,1,2),(3,5,6),(1,3,5)]
#guard g1.prim == some [(55,2,4),(34,1,3),(32,2,5),(12,1,2)]
#guard g2.prim == some [(32,2,5),(12,2,4),(13,1,2),(11,1,3)]
#guard g3.prim == some [(9,5,7),(7,2,3),(5,5,4),(3,6,5),(6,1,6),(5,1,2)]
#guard [g1,g2,g3,g4].all propertyAE
#guard [g1,g2,g3,g4].map (fun g => g.prim.map treeWeight) ==
  [some 133,some 68,some 35,some 29]

private def chain : Parents Nat := [(1,1),(3,1),(4,3),(5,4),(2,6),(6,6)]
private def d : Parents Nat := [(1,1),(2,1),(3,3),(4,4),(5,5),(6,5),(7,7)]
private def d' : Parents Nat := [(1,1),(2,1),(3,3),(4,4),(5,4),(6,4),(7,7)]
private def d'' : Parents Nat := [(1,1),(2,1),(3,3),(4,1),(5,1),(6,1),(7,7)]

#guard chain.root? 5 == some 1
#guard chain.root? 2 == some 6
#guard (chain.root? 8).isNone
#guard (Parents.root? [(1,2),(2,1)] 1).isNone
#guard d.union? 5 4 == some (true,d')
#guard d'.union? 6 1 == some (true,d'')
#guard d''.union? 1 6 == some (false,d'')

#guard (generate 3 [4,2,5]).edges ==
  [(1,2,4),(1,3,2),(2,1,4),(2,3,5),(3,1,2),(3,2,5)]
#guard (generate 3 [4,-2,5]).edges == [(1,2,4),(2,1,4),(2,3,5),(3,2,5)]
#guard (vector .undirected 3 [(1,2,0),(3,2,0)]).connected
private def disconnected := vector .undirected 4 [(1,2,0),(3,4,0)]
#guard !disconnected.connected && disconnected.prim.isNone && disconnected.kruskal.isNone
#guard (vector .directed 5 arcs).prim.isNone && (vector .directed 5 arcs).kruskal.isNone
#guard !propertyAE loopGraph
#guard (generate 1 []).prim == some [] && (generate 1 []).kruskal == some []

/-- A check beyond equal weights. Each candidate must use the input graph's
edges, have the right number of edges and span a connected subgraph. -/
private def checkTree (g : G) (t : List T) : Bool :=
  t.length == g.nodes.length - 1 &&
    t.all (fun (w,x,y) => g.weight? x y == some w) &&
    (AdjacencyVector.create .undirected g.nodes
      (t.map fun (w,x,y) => (x,y,w))).view.connected

private def checkGraph (g : G) : Bool :=
  propertyAE g && g.dfs 1 == g.dfsAcc 1 && (g.dfs 1).mergeSort == g.nodes &&
    (g.bfs 1).mergeSort == g.nodes &&
    match g.kruskal, g.prim with
    | some k, some p => checkTree g k && checkTree g p
    | _, _ => false

private def drawGraph : IO G := do
  let n ← IO.rand 1 50
  let weights ← (List.range (n*n)).mapM fun _ => do
    return Int.ofNat (← IO.rand 0 100) - 50
  return generate n weights

def main : IO Unit := do
  IO.setRandSeed 22
  let mut count := 0
  for i in [:500] do
    if count == 100 then break
    let g ← drawGraph
    if g.connected && !g.edges.isEmpty then
      unless checkGraph g do
        throw <| IO.userError s!"Draw {i} failed for {g.nodes.length} vertices and edges {g.edges}"
      count := count + 1
  unless count == 100 do
    throw <| IO.userError s!"Only {count} connected nonempty samples."
  IO.println "MST weights for g1 to g4: 133, 68, 35, 29"
  IO.println "Passed 100 connected graphs with edges (seed 22)."
