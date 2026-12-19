[
  {
    "idea": "Search near the longest element in finite E8. Take W_J of type E7 or D7 and test every w in M_J of colength k = 1, 2, 3, or 4.",
    "why": "E8 has 120 reflections, so q_w(v) = k − |{t : tv is outside I_w}|. At k = 1, writing w = w0 s_i, the omitted set is exactly w0 W_J by Bruhat order reversal. A zero-defect vertex has one reflection into that coset; a positive-defect vertex has none.",
    "compute": "Enumerate the 240 or 2160 right cosets, respectively, and store their maximal lifts and Bruhat order. For each lift v ≤ w, apply all 120 reflections. Test tv ≤ w using its coset's maximal lift, but count tv as an eligible neighbor only if tv itself is maximal and above v. By Lemma 6.1, a positive witness z can be taken maximal too.",
    "progress_signal": "Find x ≤ z ≤ w with exactly k misses at x and fewer than k at z. A certificate gives reduced words for w, x, z and the complete list of eligible upward neighbors of x, each with exactly k misses."
  },
  {
    "idea": "Test affine A2 with J = {s1} and every top w in M_J of length at most 30. This is a partial flag quotient, not the Grassmannian covered by Corollary 1.6.",
    "why": "Corollary 1.4 guarantees a positive ordinary upward neighbor y whenever q_w(x) = 0 but defect occurs above x. If y lacks the right descent s1, its maximal lift y s1 still has positive defect by Lemma 6.1, but its length difference from x is even. Thus y s1 cannot itself be a reflection neighbor of x.",
    "compute": "Build the length-30 ball using affine permutations. For each vertex, delete each letter of one reduced word and evaluate the product, retaining even the nonreduced deletions: these give all downward reflection edges, not just covers. Restrict the graph to each I_w, compute degrees there, and mark vertices with right descent s1.",
    "progress_signal": "At a marked x of degree ℓ(w), find a nonempty list of positive upward neighbors, all unmarked. Any one is the interval witness; the full upward-neighbor list with degrees and descent flags certifies that none is eligible."
  },
  {
    "idea": "Search nonspherical affine C2 Grassmannian tops. With W_J the finite signed-permutation group, take w maximal in τ^η W_J for every signed permutation η of (a,b), 1 ≤ b < a ≤ 6, excluding the longest lift in each double coset.",
    "why": "Here the quotient vertices are lattice points. Their degrees count other points on horizontal, vertical, and two diagonal lines. A nonspherical top need not preserve signed-permutation symmetry, so one can test exactly where a line count increases without mistaking that increase alone for a counterexample.",
    "compute": "Write v_ν for the maximal lift of the coset indexed by ν. Obtain Q = {ν : v_ν ≤ w} by reduced-subword enumeration, not a convex-hull approximation. By Lemma 6.1, q_w(v_ν) is the sum of the four line counts, excluding ν itself, plus 4 − ℓ(w). For each zero-defect x, test actual lift adjacency: v_μ x⁻¹ must be an affine reflection and ℓ(v_μ) > ℓ(x). Collinearity alone tests only quotient adjacency.",
    "progress_signal": "Find a positive-defect lift z above x in Bruhat order while every eligible lift adjacent to x has defect zero. Record the affine transformations for x, z, w and the four integer line counts at x, z, and every eligible neighbor."
  }
]
