[
  {
    "idea": "For k=2, start with a triangle-free planar graph whose independence number is small, then destroy every 5-cycle by subdividing as few edges as possible.",
    "why": "Replacing one edge by a three-edge path adds two vertices but increases the independence number by exactly one. Thus the cost of raising odd girth can be measured exactly before constructing the candidate.",
    "compute": "Start with C5. Choose a facial path a-b-c whose deletion lowers the independence number by one. Inside that face add a path x-y-z and edges xa, xc, zb. This raises the independence number by exactly one: taking both x and z excludes a,b,c; otherwise the new path contributes at most one. After j insertions, n=5+3j and α=2+j. Sample seeds with j=4 through 14, enumerate their 5-cycles, and solve minimum edge hitting set exactly. Replace each of the t selected edges by a three-edge path.",
    "progress_signal": "A hit with t<j is a counterexample: parity is preserved, every old 5-cycle now has length at least 7, and 2(n+2t)−5(α+t)=j−t>0. The insertion trace and selected edges specify the graph and its uniform-weight certificate. At t=j the certificate gives equality, not a violation."
  },
  {
    "idea": "For k=2, glue two individually feasible planar disks along a separating 6-cycle whose boundary coloring distributions are incompatible.",
    "why": "A fractional 5/2-coloring is a distribution on independent sets with each vertex included with probability at least 2/5. Two disk colorings glue exactly when they can give the same distribution on the 18 independent subsets of the boundary C6. Individual feasibility does not ensure this agreement.",
    "compute": "Generate a small bank of disks from C6 by inserting paths of lengths 1–4 between vertices of a common bounded face, with fresh internal vertices. Cap each disk at 18 vertices and reject odd cycles shorter than 7. For pairs of individually feasible disks, try boundary rotations and reflections. Recheck odd girth after gluing, since a short cycle can cross the seam. Use a rational LP on the two disks' independent sets, equating all 18 boundary probabilities.",
    "progress_signal": "An infeasible coupled LP on a valid gluing identifies a candidate. Export its edge list and integer dual weights w. Certify the maximum independent weight A by maximizing separately on each disk for each identical boundary trace, adding the two maxima and subtracting the duplicated boundary weight. Accept only if 2·sum(w)>5A."
  },
  {
    "idea": "For k=3, search for a rotation-symmetric arrangement of 9-cycles and short even cycles on the 42-vertex frequency-two icosahedral mesh.",
    "why": "Short even cycles let the mesh retain density outside the paper's girth bound. Threefold symmetry makes a nonuniform weight search inexpensive without weakening it: averaging an optimal fractional-coloring dual over the rotation leaves only 14 vertex weights to determine.",
    "compute": "Split each icosahedron edge at its midpoint and join the three midpoints in each face. Fix a rotation about opposite face centers. Seed with the rotation orbit of a 9-cycle, rejecting seeds containing a shorter odd cycle. In several dozen seeded orders, add whole edge orbits whenever parity-lift BFS confirms odd girth 9. Keep graphs containing a 4-, 6-, or 8-cycle. Solve the orbit-weight dual by rational cutting planes, separating with exact maximum-weight independent set on the 42 vertices.",
    "progress_signal": "The retained edge-orbit mask specifies the planar graph. After clearing denominators, the 14 weights and an exact maximum independent weight A certify a counterexample precisely when 3·sum_v(w_v)>7A. Completed dual optima at or below 7/3 rule out the tested masks, not the conjecture."
  }
]
