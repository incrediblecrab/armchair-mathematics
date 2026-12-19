[
  {
    "idea": "Repair the rejected three-block rings, starting with the reported k=2 rings that lost a simultaneous maximum. Then try k=3. Use A(k,t) for the chain on C_n, n=(2k+1)(t+1)+2, with chords from x to x+(2k+1)i+1 for 1≤i≤t and x∈{−i,1−i}.",
    "why": "These rings already have the desired independent-set obstruction; the question is what it costs to fix their odd girth. This is the cheapest targeted retest. No supplied proposal has a counterexample, and the reported evidence still favors the conjecture.",
    "compute": "Join three A(k,t), 1≤t≤4, cyclically at disjoint terminal pairs, retaining simple planar quotients with injective blocks. Give vertices their block multiplicities w. Maximize over the 64 shared-vertex traces to get M₀, and put δ=Σα(block)−M₀. Minimize C=Σ_e r_e min(w_u,w_v) over integers 0≤r_e≤k, requiring |D|+2Σ_{e∈D}r_e≥2k+3 on every short odd cycle D. Replace e by a path of length 1+2r_e, weighting each new vertex by the cheaper endpoint weight.",
    "progress_signal": "The repaired maximum is exactly M₀+C, so accept precisely when (2k+1)δ−3−C>0. For δ=1 the repair budget is 1 at k=2 or 3 at k=3. Save the terminal identifications, repair vector and maximizing trace table."
  },
  {
    "idea": "At k=2, attach K₄ or octahedral disks to faces of H, the pentagonal bipyramid with spoke u0 bisected at z and edges z1,z4 added. Test one face first, then uz1 and uz4 together, then caps on both sides of H's quadrilateral separator.",
    "why": "This is the smallest explicit extension of H left open by the log. The fixed-point masks identify where to spend the search: only metrics (1,1,1) and (1,2,2), up to permutation, can exclude an otherwise feasible triangle orbit.",
    "compute": "Replace each core edge by paths of lengths 2d and 7−2d, d∈{1,2,3}, and filter for odd girth ≥7. Test actual disk masks simultaneously on one root coloring. Only on a mismatch, solve the rational LP on branch subsets of H and each disk: total mass 5, vertex marginals 2, and d−1≤2−mass(u and v both selected)≤d on each edge. Match all eight trace masses on each attachment triangle. The distributions then glue conditionally, and each shared path need be extended only once.",
    "progress_signal": "An unscaled mismatch triggers the LP; it is not a counterexample. An infeasible LP advances only with explicit faces, disk labels and integer weights on the expanded graph whose exact maximum independent weight M satisfies 2Σw>5M."
  },
  {
    "idea": "Rewire the two chord pages of A(2,4) on 27 vertices before trying A(2,8) on 47. Keep the spanning cycle; retain at least four old chords in the small case and four per page in the larger case.",
    "why": "At either order, lowering the independence number by one suffices. The 27-vertex search tests this with fewer chord variables and a cheaper independent-set oracle; it is not restricted to heptangulations.",
    "compute": "Use Boolean chord-and-page choices. Forbid same-page crossings and all triangles and pentagons across both pages. For (n,b)=(27,11) or (47,19), seed the search with the n sets I_c={j:(c−bj mod n)<b}, using least nonnegative residues. Require a selected chord inside each set. Whenever an exact search finds any surviving independent b-set, add the same constraint for it.",
    "progress_signal": "A page-labeled edge list with verified α≤10 or α≤18 gives 54>5α or 94>5α, respectively. Exhausting the constraints rules out only the specified rewiring with unit weights."
  },
  {
    "idea": "Test rotation-invariant subdivisions of the icosahedron at k=2. Use one length on each of Nu_i, Sv_i, u_i u_{i+1}, v_i v_{i+1}, u_i v_i and u_i v_{i−1}, with indices modulo five.",
    "why": "This tests a core outside the exclusions with only 15,625 length vectors, and symmetry reduces the weight search without sacrificing any fractional witness.",
    "compute": "Use lengths 1 through 5: shortening longer paths to 4 if even or 5 if odd cannot create an odd cycle below seven, and colorings extend back in increments of two. Filter odd sums on all simple core cycles. Maximize total rotation-invariant nonnegative weight subject to M≤1 by exact rational LP. Compute M over the 832 rotation orbits of branch subsets, maximizing path-interior weights by dynamic programming with endpoints fixed.",
    "progress_signal": "An optimum above 5/2 gives six explicit lengths and, after clearing denominators, weights with 2Σw>5M. Otherwise the entire rotation-invariant subdivision family is excluded, not just its uniform weights."
  },
  {
    "idea": "At k=3, put a K₄ with two opposite edges lengthened to seven in each cube face. Identify four cyclically marked vertices of each exposed facial 9-cycle with the face corners; add no cube edges.",
    "why": "Six 16-vertex blocks need lose only one joint maximum, and the exact test has just 256 global traces. Skip markings with gaps (2,2,2,3) on every face: all four marked corners can be selected simultaneously. In the block's cyclic (16:7)-coloring, each rim edge is missed by two classes and at most one class selects fewer than four rim vertices, so every maximum rim pattern extends.",
    "compute": "Enumerate other markings up to symmetry. Along a shared cube edge, reject unequal even rim-arc lengths between its corners: the shorter even arc and the other rim's odd arc give a short odd walk. Check the surviving quotient globally. Tabulate each block's maximum P_f(S) for each exact four-corner trace. With multiplicity weights, M=max_X Σ_f P_f(X∩corners(f)), over subsets X of the eight corners.",
    "progress_signal": "Explicit markings of odd girth at least nine with M≤41 certify 3·96>7M. The six local tables and the 256-trace maximization suffice to verify the bound."
  },
  {
    "idea": "Take a three-sheeted cover of A(1,t), initially 2≤t≤8, before repairing it for k=2. Across two vertex-disjoint dual paths with four distinct end faces, swap sheets (12) and (23), respectively.",
    "why": "Branching removes eight pentagonal face copies. Face counting leaves exactly one possible winning unit-weight case, so an independence calculation can reject a lift before any repair search.",
    "compute": "Verify the lifted sphere embedding and compute α₀=3(t+2)+δ. Stop unless δ=0. The 6t−2 remaining pentagonal faces need at least 3t−1 repairs; at equality, the repaired edges pair those faces in a perfect matching of their dual adjacency graph. Enumerate such matchings and keep only those meeting every lifted 5-cycle, including nonfacial ones. Replace the matched primal edges by three-edge paths.",
    "progress_signal": "A passing matching gives |V|=15t+13 and α=α₀+3t−1=6t+5, hence 2|V|−5α=1. Record the branch paths, matching, exact α₀ and final odd-girth check."
  },
  {
    "idea": "Flip edges of the sharp chains without preserving their Hamiltonian cycle: A(2,7) first, then A(3,t) for 4≤t≤10. Merge two incident (2k+3)-faces with simple union boundary and insert a different absent antipodal diagonal.",
    "why": "One lost independent vertex suffices. Unlike chord-only flips, flipping a cycle edge can escape the interval coloring. Skip Hamiltonian final graphs: in Hamiltonian order a chord cutting off j faces spans (2k+1)j+1 edges, so the interval coloring still works.",
    "compute": "Try disjoint flips as a batch, then overlapping sequences. For a batch, enumerate the independent b-sets after all deletions, b=k(t+1)+1; the selected diagonals must hit every such set. For sequences, hitting the original interval classes is only a preliminary filter because deletions can create new maxima. Check simplicity, the final odd girth, and α exactly.",
    "progress_signal": "A flip list with α≤b−1 gives k|V|−(2k+1)α≥2k. Retain the final embedding and an exhaustive independent-set bound, not just a list of destroyed original classes."
  },
  {
    "idea": "Test simultaneous disk extensions on a cube. At k=3 bisect its edges and start with the two-center patch in each face abcd: adjacent x,y see abc and acd, respectively, through paths of lengths 1–5. Then try eight-spoke hubs. At k=2 use three-edge cube paths and the 12-rim disk obtained by deleting (20,9) from A(2,3).",
    "why": "The two-disk exclusions do not settle six disks sharing one scaffold. The two-center variant is cheapest because only the eight original corners enter its global distribution.",
    "compute": "Filter the assembled graph for simplicity and odd girth ≥2k+3. Use rational subset masses totaling 2k+1 with vertex marginals k. For the two-center patch match all 16 corner traces to a distribution on the 256 cube-corner subsets; bound disagreement mass on each even path, or agreement mass on each odd path, by its length. For hubs or opened chains, use independent-set masses on the subdivided scaffold and match every exact rim trace, including the empty trace, to its disk. Conditional sampling on the scaffold makes these LPs exact.",
    "progress_signal": "An infeasible assembly must yield explicit orientations, path lengths and integer weights with kΣw>(2k+1)M. Verify M by conditioning on the scaffold and adding disk-interior maxima, counting seam weights only once."
  },
  {
    "idea": "At k=2, insert A(1,2) into the three dodecahedron faces incident with one vertex, gluing its facial pentagon (0,1,2,3,4) by dihedral identifications. Repair the assembled seed rather than the individual disks.",
    "why": "A shared edge can pay for two pentagon repairs. Prioritize rims receiving at least two repairs: their final length is at least nine, outside the reported universal heptagon-extension test.",
    "compute": "Enumerate inclusion-minimal edge sets F hitting every seed 5-cycle. Normalize nonnegative seed weights by w(I)≤1 for every independent set. For each choice of one endpoint r(e) per repaired edge, maximize 2Σw−Σ_{e∈F}w_{r(e)} by rational LP. Maximizing over choices implements C=Σ_{uv∈F}min(w_u,w_v) exactly. Replace each selected edge by a three-edge path with both new weights equal to its endpoint cost.",
    "progress_signal": "An optimum above 5 gives a candidate. Record the rims and F, verify odd girth ≥7, and check 2W−5M−C>0 with integer seed weights: the repaired total and maximum are exactly W+2C and M+C."
  },
  {
    "idea": "At k=5, take a double cover of A(4,3) branched inside two distinct faces. Swap sheets across a dual path between them, then repair an inclusion-minimal hitting set of lifted 11-cycles, allowing asymmetric repairs.",
    "why": "This probes a larger k with an explicit seed. Unit weights cannot win: for A(4,t) the unbranched faces force at least 2t repairs, while lifting a base maximum bounds the initial unit defect by 2t. Only a weighted search is worth running.",
    "compute": "Enumerate face pairs and all lifted 11-cycles. For each minimal hitting set F, normalize nonnegative seed weights by W=1. Maximize 5W−11M−C by rational LP over cheaper-endpoint choices, with M≥w(I) for every independent set and C=Σ_{uv∈F}min(w_u,w_v). Give both new vertices of each three-edge repair its endpoint cost.",
    "progress_signal": "Require a positive exact optimum, a verified simple sphere embedding and final odd girth ≥13. The branch faces, repaired edges, cleared weights and exact seed M then certify 5(W+2C)>11(M+C)."
  }
]
