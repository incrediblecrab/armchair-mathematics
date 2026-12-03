[
  {
    "idea": "Join unequal three-port patches by mixed-length paths. Let P be the cycle 0–1–2–3–4–0 with paths 4–5–6–0, 6–7–8–1 and 8–9–10–2. Form C by matching ports h=(3,5,7,9,10) in order to the cycle 11–12–13–14–15–11. Test C−0 against C−11, then each against the log's two-rail module minus hub x, using the deleted vertices' neighbors as ports. Start with lengths (1,1,2), varying the bijection; test (1,2,2) for the rail joins.",
    "why": "This directly targets the unresolved unequal-cut case at low cost. A direct seam forbids endpoint overlap; a length-two seam requires it. The proposed deletions at 5 and 1 add no patch types: C has two squares attached to alternate vertices of an eight-cycle, making 5 equivalent to 0 and 1 equivalent to 11. The log favors the fractional bound; none of these candidates contradicts the proved independence bound.",
    "compute": "Set p=3/8. Couple variable exact-p laws on both patches by an 8×8 table of port masks. For each seam, its both-selected mass t must satisfy t=0, t≥1/8 or t≤1/4 for length 1, 2 or 3. These conditions are jointly exact by conditional filling of the disjoint path interiors. Skip a length-three variant if its length-one replacement passes: the latter imposes the stronger constraint.",
    "progress_signal": "Infeasibility with both patch laws free is decisive, unlike failure of a fixed pair of laws. Recover nonnegative integer weights on the expanded graph and verify 8A<3W, where W is total weight and A is the maximum over the 64 mask pairs of both patch optima plus the permitted path-interior optima."
  },
  {
    "idea": "Test six direct joins with a path inside one patch. Match (7,9,10) of P to (3,12,15) of C−11 in each order, then add a length-three path between 3 and 5 in P.",
    "why": "Only six small optimizations are needed. The proposed length-two variant adds no separate test: its midpoint can copy vertex 4, already adjacent to both 3 and 5. Thus it has the same fractional chromatic number as the join without the path, which is itself a subgraph of the length-three variant.",
    "compute": "On each join without the path, minimize Pr(3 and 5 selected in P) over exact-p local laws and a compatible three-port coupling. The completed graph passes exactly when the LP is feasible and its minimum is at most 1/4.",
    "progress_signal": "An infeasible core or a rational minimum above 1/4 identifies the graph to certify. Verify integer weights by conditioning on the seam masks and on selection of 3 and 5, including the two new interior vertices in A."
  },
  {
    "idea": "Attach five-port patches on opposite sides of a decagon. Use P on one side; use either P or a dodecahedron minus a facial pentagon on the other. Match the first patch to five belt positions and the second to their complement, in facial order. Start with (0,1,3,6,8) for identical patches and (0,1,4,6,8) for unequal ones; vary positions and dihedral alignments up to isomorphism.",
    "why": "These 32- and 36-vertex graphs test two patches against the same belt law. The alternating-belt proposals are already included. The unequal case is particularly inexpensive relative to its novelty: every alignment has exactly 123 belt branches.",
    "compute": "For each independent belt subset J, delete the ports matched to J from each patch. Its branch value is w(J) plus the two remaining patch optima. Minimize the maximum of these 123 values by rational LP with w≥0 and W=1.",
    "progress_signal": "An optimum below 3/8 gives integer weights after scaling; the 123 recomputed branch values certify A. For alternating identical patches the unit-weight optimum is already 14 on 32 vertices, so go directly to nonuniform weights."
  },
  {
    "idea": "Stack five rotated ear layers before capping. Start with a pentagon and its cyclic port list. Rotate the list left by r; add paths p4–a–b–p0, b–c–d–p1 and d–e–f–p2; replace the list by (p3,a,c,e,f). After five layers match a pentagon to the final list. Start with rotations (0,1,3,0,2), then vary the last four rotations.",
    "why": "This extends the sharp one-layer cap to 40 vertices while retaining only five boundary bits. There are just 625 rotation strings before isomorphism filtering.",
    "compute": "Keep the exact maximum weight for each active-port mask, counting each new vertex once. Close with the eleven independent pentagon masks. First compute unweighted α; if α=15, test whether the constant p vector lies in the convex hull of the maximum-set indicators. Otherwise use the transfer as the maximum-weight oracle in the normalized rational LP.",
    "progress_signal": "At α=15, failure of the maximum-set hull test is decisive; α>15 does not settle the weighted test. Verify any resulting integer witness by the unrestricted five-bit transfer."
  },
  {
    "idea": "Test a ring with three edges per seam. Add the ear 9–11–12–13–10 beside edge 9–10 of P. In each copy use L=(12,13,3) and R=(11,7,5), joining R coordinatewise to L of the next copy. Test periods 3, 5 and 7.",
    "why": "The three outgoing ports are independent, so all eight outgoing masks occur. The logged all-period reduction for two-edge seams does not settle these rings. Rotation symmetry keeps the weight search at 14 variables even at period seven.",
    "compute": "Normalize the weights of one repeated patch to sum to 1. Let M[s,t] be its maximum weight with right mask exactly t and left mask disjoint from s. The full A is the maximum weight of a closed k-step walk in M. Minimize it by rational LP using this transfer for separation.",
    "progress_signal": "The strict threshold is A<3k/8, not A<3/8. A hit supplies a period, integer-scaled patch weights and an eight-state table from which the full optimum can be checked."
  },
  {
    "idea": "Use four different patches at the vertices of a tetrahedron: C−11 with ports (3,12,15), C−0 with (1,4,6), the rail module minus x with (y,u1,u2), and a pentagon with leaves s,t at 0,1 and ports (s,t,3). Assign ports to neighbors in increasing index order first, then vary inequivalent assignments.",
    "why": "The identical-patch tetrahedron reduction does not couple four different mask laws. The leaf patch gives a concrete restriction: its full-port event leaves only one selected pentagon vertex, so that event has probability at most 1/8 at demand p.",
    "compute": "Couple the four variable local laws by a single rational table on 3^6=729 seam-compatible tuples: each edge selects neither endpoint or one specified endpoint. Match the four mask marginals to their local laws. Conditional sampling inside the patches makes this test exact.",
    "progress_signal": "Global infeasibility matters; pairwise coupling failures for prescribed laws do not. For integer witness weights, the largest sum of four mask-conditioned optima over the same 729 tuples is the exact A."
  },
  {
    "idea": "Subdivide opposite sheets differently in a planar double cover of C. Lift all edges within sheets except 3–4 and 11–12, which switch sheets. On the five cap spokes in h order, subdivide one lift and leave its mate direct. Start with sheet choices (0,1,0,1,0) and lengths (2,3,2,3,2); vary both modulo global sheet exchange.",
    "why": "The switched edges border the common face 3–4–5–12–11, allowing the planar slit-and-glue construction. The direct-edge component has 32 branch vertices. A law pulled back unchanged from C cannot fill a length-two lift, but a sheet-dependent law might.",
    "compute": "On the direct-edge graph impose exact-p marginals and only the five actual path constraints: endpoint intersection at least 1/8 for length two and at most 1/4 for length three. Solve over rational independent-set laws.",
    "progress_signal": "Failure must persist after sheet symmetry is removed from the law. Verify any integer separator on the expansion by maximizing over direct-edge independent sets and adding the five endpoint-conditioned interior optima."
  },
  {
    "idea": "Cap both sides of a five-patch ring with copies of P as poles of a pentagonal bipyramid. First use the log's tight block B at each equator site, adding path 4–8–9–10–11–5 and assigning (8,9,10,11) cyclically to north, east, south, west with shifts (0,1,0,1,0). Alternatively use the logged C16 patch with chords (2,14),(3,12),(5,11),(7,10),(8,15),(9,13), assigning (0,1,4,6) to west, north, east, south. Vary the relative pole alignment in facial order.",
    "why": "The two poles constrain the same ring, unlike the tested uncapped rings. The B version has the stronger starting point: weights one on the five blocks and zero elsewhere give W=40 and A=15, forcing every positive-mass row of a feasible law to take three vertices in every block.",
    "compute": "Test the forced rows first for the B version. For unrestricted weighted optimization in either version, condition on both five-bit pole masks, forbid their matched equator ports, and run a closed five-step transfer remembering the previous east-port bit.",
    "progress_signal": "Infeasibility on the forced rows is decisive for B. Extract weights on the full graph and use the unrestricted transfer to verify strict 8A<3W; the starting equality alone is not a violation."
  },
  {
    "idea": "Merge the sevenfold Petersen planarizations into one crossing-patch search. Draw the outer cycle and spokes of G(7,2) around a regular inner heptagon with chords i–(i+2). Replace each crossing by C−{11,12}, using cyclic ports (3,5,13,15), or by four facially ordered ports of P with the fifth unused. Repeat each dihedral assignment by rotation; other inequivalent edge-end deletions of C are secondary.",
    "why": "The nonplanar seed has α=5 on 14 vertices, but its deficit does not survive as a unit-weight certificate: on the replacement, weights one on the old vertices alone give A=7, attained by all inner vertices and bounded by the seven spokes. This makes the construction lower priority despite its symmetry.",
    "compute": "Average weights over rotations, leaving 16 variables for the deleted-cap patch or 13 for P. Enumerate old-vertex choices respecting only the surviving rim and spokes. Tabulate each patch optimum by exact four-port mask; the interpatch segments form a seven-cycle with one edge per seam, so a closed two-state transfer gives the completion optimum.",
    "progress_signal": "Require integer weights and strict 8A<3W on the actual 112- or 91-vertex planar graph. Enforcing the removed inner chords in the oracle would give an invalid certificate."
  },
  {
    "idea": "Distribute three P patches and three pentagons over a plane octahedron. In K₂,₂,₂ with opposite pairs (x,X),(y,Y),(z,Z), double edges xy, Xz and YZ in narrow strips. Put P at x,X,Y and pentagons elsewhere; attach incidences to distinct ports in facial order and vary inequivalent P orientations.",
    "why": "This gives a 48-vertex cubic planar test in which each patch must accommodate several neighbors. It is less targeted than the sharp-cut constructions and has a larger joint mask search, but that search is finite and exact.",
    "compute": "Tabulate each disk's maximum weight by exact port mask: eleven masks per pentagon and 24 per P, since 9–10 is its only port edge. Maximize the sum over globally seam-compatible tuples and use that oracle in the normalized rational weight LP.",
    "progress_signal": "A strict optimum below 3/8 yields an attachment order and integer weights. Recomputing the six local tables and their compatible maximum certifies A without assuming independently chosen disk laws can be glued."
  }
]
