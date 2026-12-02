[
  {
    "idea": "Test whether characteristic-two torsion changes the root count for a simplicial matroid. Start with the six-vertex triangulation of the real projective plane with triangles T={123,124,135,146,156,236,245,256,345,346}.",
    "why": "The ten oriented triangle boundaries in T form a circuit over F₂ but are independent over F₃. Adding triangles can introduce four-triangle tetrahedral circuits over both fields. This gives a controlled comparison: the same labeled complex has the same short circuits but a different dependency at rank nine.",
    "compute": "Add 2–5 of the ten missing triangles, up to vertex permutations preserving T, retaining cases containing a tetrahedral boundary. For each field use columns ∂(ijk)=e_jk−e_ik+e_ij for i<j<k. There are at most 2^15 subset ranks to compute by elimination. Keep F as a flat exactly when every single-element extension raises rank; solve AH*=B on these flats and extract G.",
    "progress_signal": "Compare the two fields for each identical triangle set. For either field, put Q=G/gcd(G,G′). A Sturm count on (−∞,0) smaller than deg Q certifies failure, including when G has repeated roots. Record the added triangles, field, integer H*, and endpoint variations; a difference between the two polynomials alone is not a failure."
  },
  {
    "idea": "Test series expansions of the dual non-Pappus matroid against matched Pappus controls, concentrating the expansion on the three points whose collinearity distinguishes them.",
    "why": "Take the rank-three matroid with three-point lines 123,456,157,247,168,348,269,359; all uncovered pairs are two-point lines. In the control add the line 789. Replace 7,8,9 by parallel classes of sizes a,b,c before dualizing. In the control, {1,…,6} is then a six-element circuit; in the non-Pappus dual it is independent. Meanwhile the complement of line 157 is a circuit of size 4+b+c in both. The weights thus move one circuit size relative to another without changing the paired ambient ranks.",
    "compute": "Scan 1≤a≤b≤c≤4 with a+b+c≥6; the dual ranks are 3+a+b+c. For the expanded primal N, compute r*(F)=|F|+r_N(E−F)−3 from the occupied point classes. Test flatness by single-copy extensions. There are at most 2^6·5^3=8000 occupancy vectors. In AH*=B, weight each extension f≤g by ∏ᵢ binom(mᵢ−fᵢ,gᵢ−fᵢ), where mᵢ is the class size.",
    "progress_signal": "Compare (1,4,4), (2,3,4), and (3,3,3) first: all have rank twelve, so changes in isolated gamma-root gaps are not a degree effect. If a pair disappears, recompute on labeled flats and report the triple, the choice of line 789, H*, and a square-free Sturm deficit."
  },
  {
    "idea": "Test rank-eleven planar rigidity matroids of braced K₃,₄. Add at least one edge inside each part and at most four edges in total.",
    "why": "These graphs have rigidity circuits on three scales: a K₄ on four vertices, a K₃,₃ plus one internal edge on six, and the original K₃,₄ on seven. Changing two braces in the four-vertex part from adjacent to disjoint changes which small circuits overlap while preserving rank and edge count.",
    "compute": "Enumerate brace sets up to S₃×S₄. With at most sixteen edges, tabulate independent masks exactly by Laman sparsity: every vertex subset U of size at least two must span at most 2|U|−3 selected edges. Take subset maxima of independent sizes to get all ranks and flats. Compute G by Theorem 4.9 on flat covers: label F⋖T by min(T−F), count saturated chains by number of ascents, and discard chains with consecutive ascents or a final ascent.",
    "progress_signal": "At fixed brace count, compare the adjacent and disjoint cases by exact root isolation of the gamma quintic. A narrow gap identifies which brace changes to prioritize, not a counterexample. For any root deficit, reproduce H* independently by AH*=B on the same flats and give the brace list and square-free Sturm count."
  }
]
