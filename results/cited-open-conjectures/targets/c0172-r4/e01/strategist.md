[
  {
    "idea": "A partially stellated polygon may force incompatible color requirements on its boundary.",
    "why": "Inserting a vertex into a triangular face and joining it to all three corners forces those corners to have distinct colors: they are exactly its open neighborhood. Marking only some faces imposes these inequalities while leaving nearby unmodified degree-2 and degree-3 boundary vertices equally rigid.",
    "compute": "Enumerate triangulations of 7- through 10-gons up to dihedral symmetry and insert one vertex in each face of a chosen subset. Use exactly one color per vertex. At degree 2 require the two neighbors to differ; at degree at least 3, for each of the six color pairs require some neighbor outside that pair. Impose no edge-properness clauses.",
    "progress_signal": "For an UNSAT instance, output the polygon diagonals, marked faces, and a checked LRAT proof. If every instance is SAT, this rules out the entire stated range, not just selected markings."
  },
  {
    "idea": "Two individually colorable disks may become incompatible when glued along a two-edge boundary path.",
    "why": "Agreement on the colors of the three shared vertices is not enough: their final degrees can increase, yet the two patches may supply the same neighbor colors instead of the missing third color.",
    "compute": "Generate up to 64 inequivalent patches on at most eight vertices by deleting a vertex from a plane triangulation and marking an outer path x-y-z with nonadjacent ends. For each labeled color triple on x,y,z, enumerate the attainable triples of neighbor-color masks subject to every off-path vertex's demand. Glue pairs in both path orientations. Match the shared colors, union the masks vertex by vertex, and test against the degrees in the glued graph.",
    "progress_signal": "The signature of this mechanism is two colorable patches with a common shared color triple but zero compatible mask pairs over all shared triples. Output both marked embeddings and the exact tables; their empty join certifies the glued graph."
  },
  {
    "idea": "Deleting one vertex from a 5-connected triangulation may expose an obstruction with no low-degree vertices or three-vertex separator.",
    "why": "The remaining disk is 4-connected and has minimum degree at least 4. A coloring guaranteed for the original triangulation can lose a third neighbor color at several rim vertices when the deleted vertex disappears.",
    "compute": "Test one deletion per vertex orbit of 5-connected triangulations on 12–18 vertices. Fix one remaining vertex's bit to zero. Enumerate the set B of binary assignments nonconstant on every open neighborhood, then compute S = |{(p,q) in B² : p XOR q is in B}| by exact integer XOR convolution. The largest table has 65,536 entries.",
    "progress_signal": "S is exactly the number of valid four-colorings with the fixed vertex colored 00: a neighborhood sees at least three bit pairs iff p, q, and p XOR q are all nonconstant there. Thus S = 0, together with the triangulation, deleted vertex, and reproducible count, certifies a counterexample; S > 0 rules that deletion out."
  }
]
