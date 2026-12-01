[
  {
    "id": "H1",
    "idea": "Test the same triangle-boundary matrix over Q and F₂, using a triangulated real projective plane whose rank changes with the field.",
    "why": "The ten facial triangles are independent over Q but form a circuit over F₂. Adding any nonfacial triangle restores rank 10 over F₂. This gives matched matroids of the same rank in which the large circuit persists on only one side, so its effect on flags can be separated from a change of polynomial degree.",
    "compute": "Take facets B={123,126,135,145,146,234,245,256,346,356} on six vertices. For each set D of two through five nonfacial triangles, modulo vertex permutations preserving B, use columns e_jk−e_ik+e_ij for ijk in B∪D, indexed by oriented edges with i<j<k. Compute all subset ranks over each field by exact elimination, extract flats, and obtain the gamma polynomial g from Theorem 4.9. Each matrix has at most 15 columns.",
    "progress_signal": "A Sturm count on (−∞,0) below deg(g/gcd(g,g′)) for the square-free part is a hit: retain D and the field, and independently compute the exact H* by Propositions 4.6–4.7. If all pass, determine whether one set of rational cuts separates the roots across both characteristics; that is stronger evidence than agreement of root counts."
  },
  {
    "id": "H2",
    "idea": "Search high-rank duals of rank-three grid matroids with independently selectable three- and four-point lines.",
    "why": "A line of size h in the primal gives a circuit of size n−h in the dual. Thus four-point lines create circuits below the dual rank n−3, outside the paving exclusion, while three-point lines change the circuit-hyperplanes. Both counts can be varied independently without risking an unrealizable line profile.",
    "compute": "For q=5,7 use points {0,1,2,3}×F_q, deleting (3,v) for 0≤v<s, 0≤s<q. Declare the rows of size at least three long lines. Also select any i of the q(q−s) four-point and j of the qs three-point traces v=tu+b; all remaining uncovered pairs are two-point lines. For the dual, start with the uniform gamma polynomial U and add G_h−U per long line of size h, where G_h is the dual gamma polynomial for a single h-point line on the same n points. Compute G_h by subflat recursion grouped by counts inside and outside that line. Additivity follows by expanding each flag's flat tests by inclusion–exclusion inside the next flat: the resulting subset ranks are tested on a chain, and its nested complements can deviate from uniform rank on at most one long line.",
    "progress_signal": "For each (q,s), strict common rational cuts at the four corners of the (i,j) rectangle certify every interior case by affinity. If the corners lack such cuts, Sturm-test the integer grid. For a deficit, select the first i and j traces in lexicographic (t,b) order and rebuild H* directly from the dual rank oracle r*(A)=|A|−3+r(E∖A)."
  },
  {
    "id": "H3",
    "idea": "Test intermediate monomial arrangements, where an integer parameter realizes an exact mixture of two endpoint gamma polynomials.",
    "why": "In C^r take all hyperplanes x_i=ζ^a x_j for i<j and 0≤a<m, with ζ a primitive mth root, and add x_i=0 for i≤k. In a flag of intersections, the coordinates forced to zero form nested sets. If a singleton zero set occurs, its index is unique throughout that flag. By coordinate symmetry, exactly k/r of the full arrangement's flags involving a singleton survive, while all other flags survive. Hence g_k=((r−k)g_0+kg_r)/r. An incompatible mixture here would be an actual matroid, not a formal combination.",
    "compute": "Start with r=7,9,11 and m=2 through 16, then 32 and 128. Compute only k=0,r by Propositions 4.6–4.7, grouping flats by zero-set size and the sizes of the remaining blocks of coordinates with fixed ratios. In a refinement, splitting a nonzero block inherits its ratios; a block of size b released from the zero set has m^(b−1) ratio choices. For k=0 forbid singleton zero sets. Form every intermediate g_k by the exact identity.",
    "progress_signal": "Strict common cuts for the two endpoints certify every k at that (r,m). Without common cuts, test each integer k by square-free Sturm count; only a deficit, together with (r,m,k) and the exact H* of its normal-vector matroid, counts as a counterexample. Shared cuts would reinforce the log's present evidence in favor of the conjecture."
  }
]
