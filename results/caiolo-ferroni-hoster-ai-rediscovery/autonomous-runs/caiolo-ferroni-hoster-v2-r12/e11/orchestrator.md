{
  "action": "deepen",
  "reason": "Delete a whole rectangle of edges from the F₄ coloring construction. Unlike a single missing edge, a missing K₂,₂ adds 18 points arranged in two affine geometries. This tests how their shared directions affect the flag counts.",
  "hypothesis": {
    "idea": "Take the projective proper F₄×-colorings of K_{a,b} minus K_{u,v}, with u<a and v<b, and test their truncations. Compare a nearly spanning rectangle with one that leaves several vertices untouched on each side.",
    "why": "An untouched vertex on each side forces a left-exclusive and a right-exclusive color. Normalize the left color to 1. If a third color is shared, it occurs on nonempty subsets I and J of the two rectangle sides, and every such pair is allowed. There are exactly two choices for the right-exclusive color, hence exactly 2(2^u−1)(2^v−1) new points. Allowing I or J to be empty completes each choice to a binary affine geometry; the two ambient spans intersect in the rank-(u+v) rectangle coordinate subspace.",
    "compute": "Start with (a,b)=(4,4),(4,5) and 2≤u,v≤3, testing 7≤r≤a+b; then prioritize larger rectangles at rank 9. Generate flats by actual F₄ column spans, using permutations within each of the four vertex blocks to merge orbits. Compute H* by multiplicity-weighted incidence inversion and count distinct negative, zero and positive roots of Q exactly by square-free factorization and Sturm. Rebuild any failing case from the explicit columns without orbit compression."
  }
}
