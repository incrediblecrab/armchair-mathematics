[
  {
    "idea": "Look for a 16-vertex graph with independence number 6 whose maximum independent sets cannot cover every vertex equally.",
    "why": "At demand 3/8 the expected set size must be at least 6. If alpha(G)=6, every sampled set must therefore be maximum and every vertex marginal must equal 3/8. This tests the conjectured fractional extension without disputing the proved independence bound or the historical attribution.",
    "compute": "Generate connected simple planar cubic cores on 12, 14 and 16 vertices. Subdivide edges, allowing repeated subdivisions, to reach order 16; discard graphs containing triangles or an independent 7-set. Enumerate the maximum sets of each survivor. When alpha=6, use rational linear programming to test whether their incidence vectors have the constant vector 3/8 in their convex hull.",
    "progress_signal": "An infeasible hull LP gives a separating weight vector. Clear denominators and add a sufficiently large common integer to favor maximum sets. Publish the edge list, nonnegative weights w, and enumerated M=max_I w(I), checking 8M<3w(V). A feasible mixture instead certifies that candidate satisfies the extension."
  },
  {
    "idea": "Test whether the fractional obstruction in the nonplanar generalized Petersen graph G(7,2) survives a minimal planarizing edge deletion.",
    "why": "The seed starts strictly beyond the threshold: it has 14 vertices and independence number 5. Deletion can admit a 6-set and destroy the uniform-weight obstruction without necessarily destroying a nonuniform one.",
    "compute": "Use edges a_i a_(i+1), b_i b_(i+2), a_i b_i, with indices modulo 7. Enumerate deletion sets of at most four edges. Keep planar results for which restoring any deleted edge breaks planarity, and deduplicate. For each, enumerate maximal independent sets and minimize t over rational w>=0 with w(V)=1 and w(I)<=t for every listed set.",
    "progress_signal": "An optimum strictly below 3/8 is a hit. Record the deleted edges, planar embedding and scaled integer weights; verify the maximum weight independently over all 16384 vertex subsets. The nonplanar seed itself does not count."
  },
  {
    "idea": "Search for two planar patches that each admit demand 3/8 but whose four boundary vertices cannot be coupled across a matching.",
    "why": "Individual vertex marginals do not specify which boundary vertices occur together. Four joining edges can make the two patches' joint inclusion patterns incompatible even when neither patch is an obstruction alone.",
    "compute": "Make patches by deleting both endpoints of one representative of each edge orbit of the cube, pentagonal prism, heptagonal prism and dodecahedron. The four surviving neighbors are the ports. Pair patches in every cyclic-order-compatible matching, including reflections. Enumerate independent sets locally, grouped by their four-bit port masks. Use a rational LP for the two local distributions with vertex marginals at least 3/8 and a coupling of their mask probabilities supported only on disjoint matched masks.",
    "progress_signal": "If both local LPs are feasible but the coupling is infeasible, extract nonnegative integer separating weights for the joined graph. Certify the strict gap by computing M as the largest sum of the two patch maxima over compatible mask pairs and checking 8M<3w(V). Feasible couplings rule out the tested joins, not the conjecture."
  }
]
