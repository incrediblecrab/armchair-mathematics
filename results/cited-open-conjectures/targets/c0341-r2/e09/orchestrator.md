{
  "action": "deepen",
  "reason": "Two octahedra sharing a triangle give a nine-vertex core not settled by either octahedron’s coloring test: both sides must extend the same boundary coloring. At k=2 this compatibility can be tested exactly for arbitrarily many pieces, without a size cutoff.",
  "hypothesis": {
    "idea": "A planar tree of triangular-face gluings of K₄ and octahedral pieces may force incompatible boundary colorings even though each piece is colorable in isolation.",
    "why": "For a fixed ordered, tightened boundary triangle, each realized disk has a finite mask: the S₅-orbits of triples of 2-subsets that extend across it. Equal orbits can be aligned by a color permutation. Keeping masks of actual disks distinguishes a genuine obstruction from the mere absence of one orbit that works for every disk.",
    "compute": "First test pairs of octahedral masks with matching boundary metrics for disjointness. Then start with empty-interior triangles and compose disks: enumerate colorings of one labelled piece, require its child-face orbits to satisfy all chosen child masks simultaneously, and project onto the parent face. Iterate to saturation, keeping only inclusion-minimal realized masks per ordered metric and a construction witness for each; composition is monotone. Match tightened metrics so a separator excursion cannot shorten a walk of either parity. No empty mask at saturation excludes this whole family at k=2. An empty mask rules out only a (5:2)-coloring: reconstruct the graph, verify simplicity, planarity and odd girth at least seven, then solve the fractional dual exactly. Claim a counterexample only with explicit weights of total W and certified maximum independent-set weight M satisfying 2W>5M."
  }
}
