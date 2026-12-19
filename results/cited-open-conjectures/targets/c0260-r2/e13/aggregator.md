[
  {
    "idea": "Close the Hamiltonian case while preserving the specified ordinary matching M. The exceptional case has a direct coloring certificate.",
    "why": "This removes the need for the Hamiltonian cross-switch in the bridge argument. It strengthens the positive evidence for (1²,2⁴); the log reports that [9] already settled (1,2⁷) affirmatively.",
    "compute": "On the Hamiltonian cycle, color one alternating matching 1 and let N be the other. The strong-conflict graph on N is the simplified contraction G/N. It is connected with maximum degree four, so Brooks leaves only K₅. In that case label the cycle 0,…,9, with contracted pairs aᵢ=2i, bᵢ=2i+1. M lifts the five diagonals i→i+2 modulo five. Let tᵢ=1 if bᵢ serves the forward diagonal and 0 if aᵢ does; the other end serves the backward diagonal. If tᵢ=tᵢ₊₂=1, swapping alternating matchings makes the chord bᵢaᵢ₊₂ duplicate a cycle adjacency in the new contraction, so it is not K₅. Otherwise rotate the indices so the 1-bits lie in {0,1}.",
    "progress_signal": "For all four remaining bit patterns, color M with 0 and cycle edge j(j+1 mod 10) with digit j of 5125431432, starting at j=0. Repeated strong digits are three cyclic positions apart, and the incident strong-color sets are disjoint across every chord. This certifies the fixed-M Hamiltonian step, not the whole conjecture."
  },
  {
    "idea": "Audit critical-subgraph propagation at total cycle length 18, then symbolically for larger length pairs. Merge all stretch and matching-switch proposals into this test.",
    "why": "Length 18 is the first case not covered by the certified two-odd-cycle table. Testing the claimed structural implication is cheaper and more diagnostic than searching only for failed colorings.",
    "compute": "Start with the logged 7+9 graph: replace (8,9) by 8–16–17–9 and replace (10,14) by (10,16),(14,17). Try defects 4 and 12 first, then all pairs on distinct joins. Give the unique path perfect matching of each punctured cycle color 1. On the n remaining cycle edges R, form H=L(G)²[R], squaring before restriction. Check 2|E(H)|≤4n+2 and peel vertices of degree below four from each H−v. Generalize by encoding two odd cycles, a partial matching of chords and joins, and the two marked joins; search for either bound violation or a nonempty proper subset of minimum conflict degree four.",
    "progress_signal": "A surviving core or excess edge count gives a labeled witness against a specific proof step. Test H for four-colorability separately. Even an uncolorable H rules out only those prescribed choices; a counterexample requires a checked unrestricted six-color refutation on G."
  },
  {
    "idea": "Isolate the long-cycle extension in the proposed 7+9+11+13 family rather than repeating the 7+9 enumeration.",
    "why": "The short start already has a certificate. Lengths 11 and 13 test the long-cycle list argument where an error would matter, without conflating a bad prescribed defect with an impossible extension.",
    "compute": "For each length, enumerate or symbolically cover boundaries consisting of disjoint nonconsecutive chords, past ports with singleton strong bans, and future ports, with at least one past port. Seek a cyclic word on 1–5: unequal neighbors, unequal strong symbols two positions apart, disjoint incident strong sets across chords, no past ban used, and a 1 at every future port. Do not prescribe alternation or a defect. Each word covers every boundary satisfying those checks; certify exhaustion of the uncovered states. For a failed boundary, test realizability on consecutive cycles of lengths 7,9,11,13 with joins (1,12),(4,8),(0,16),(7,27),(26,39).",
    "progress_signal": "An uncovered boundary with a checked word-infeasibility proof isolates a failure of the extension claim. Coverage certifies these lengths only. On any realized failure, release the boundary colors and M before testing the full graph."
  },
  {
    "idea": "Merge the bridge searches into one rooted-lobe test: can a pendant stub receive a strong color?",
    "why": "If both lobes permit ordinary stubs, their incident strong sets fit disjointly among four colors. If a lobe permits a strong stub but no ordinary stub, both other root edges must be ordinary: otherwise the stub could take the missing ordinary color. It therefore glues to any strong stub on the opposite side. Thus a failed bridge join requires a lobe forbidding a strong stub; three copies of that lobe at a hub are uncolorable because at least one hub edge must be strong.",
    "compute": "Generate connected simple lobes with one degree-two root and all other vertices cubic, up to rooted isomorphism. Include internal bridges and roots on triangles; suppressing the root can produce a marked double edge. Skip certified lobes. Add a leaf at the root and fix only its edge to strong color 2. Start with odd orders through 23. Treat 23 as exhaustive only after verifying that [10] applies to this exact palette for every connected cubic graph above order 70: the three-copy hub has order 3|B|+1.",
    "progress_signal": "A failed strong-stub test immediately supplies an explicit hub to certify by unrestricted UNSAT. Positive stub witnesses eliminate each tested lobe as a strong-stub obstruction without enumerating partners, asymmetric forks, or two-copy joins."
  },
  {
    "idea": "Compose split-K₅ tiles by exact two-port signatures, with a cheap ordinary-edge test before searching rings.",
    "why": "A single marked-edge coloring per tile can eliminate every ring length at once. This tests the proposed equality obstruction without assuming all split edges must be strong.",
    "compute": "For each of the 3⁵ balanced splits of K₅, first try to color the intact tile with the lifted edge 01 ordinary 0. Its two endpoint strong sets are then disjoint and each has size at most two; permute them into fixed disjoint pairs of colors at ports 0 and 1. All tiles with such certificates compose cyclically. If exceptions remain, remove 01, add a stub at each port, and enumerate jointly attainable states (stub color, other incident strong set). Compose around rings of 2–7 tiles, requiring equal stub colors and disjoint opposite sets at each join.",
    "progress_signal": "Ordinary-edge witnesses for all tiles settle the entire family positively. Otherwise an empty cyclic composition identifies specific tile splits and a ring order for an unrestricted full-graph refutation."
  },
  {
    "idea": "Test the 576 two-fragment couplings of the 7+9 graph before larger substitution families.",
    "why": "This is a small, explicit whole-graph test. Each old defect vertex receives two fragment edges, so a certificate requiring all joins to have ordinary color 0 does not apply.",
    "compute": "Delete (3,4),(4,5),(11,12),(12,13) from the logged graph. Use two copies of the fragment with edges 01,05,12,16,27,35,36,46,47,57. Attach ports (0,2,3,4) bijectively to (3,4,11,12) and (5,4,13,12), respectively. For each of the 24² choices, seek four induced matchings in the full graph whose deletion leaves maximum degree at most two and no odd cycle; the remainder then alternates in the two ordinary colors.",
    "progress_signal": "A positive witness is directly checkable on the 32-vertex graph. For a negative, retain both port permutations and a checked unrestricted six-color refutation, not an obstruction inherited from the old defects."
  },
  {
    "idea": "Test partial three-port substitutions on Petersen using the explicitly labeled 7+9 fragment.",
    "why": "Unlike full replacement, this leaves a bare host vertex incident to three replacement pieces. The three-edge cuts also keep the graph outside the known 3-edge-colorable case: a proper three-edge-coloring would contract to one of Petersen.",
    "compute": "In the disjoint-two-subsets model of Petersen, replace {2,3}, {2,4}, {3,4}, and {0,2} by copies of the logged 7+9 graph minus vertex 4 or 12. Try all three-port bijections, giving 12⁴=20,736 labeled choices of order 66. Solve without prescribing any matching, defect, or port color. One exact encoding labels edges by four strong colors or a residual label, forbids strong repeats at full line-graph distance at most two, bounds residual degree by two, and requires opposite vertex bits on every residual edge.",
    "progress_signal": "Residual paths and even cycles give the two ordinary classes explicitly. A negative requires the four deleted vertices, port bijections, and a checked refutation on the assembled graph."
  },
  {
    "idea": "Use maximal-matching labels for a symbolic whole-graph search, starting at 12 matched pairs and two exposed vertices.",
    "why": "This is the broadest and highest-cost proposal. The structural matching is not a color constraint, so a negative cannot be caused by fixing the wrong ordinary class.",
    "compute": "Give matched endpoints two free incidences each and exposed vertices three. Pair incidences subject to simplicity, connectivity, and no exposed–exposed edge. Solve each surviving graph unrestricted. A witness labels the incidences at each vertex distinctly. With S(u) its incident strong colors, a new pairing is certified whenever paired labels agree on c and S(u)∩S(v)⊆{c} at every edge uv. Block all pairings covered by that witness with one clause requiring at least one incompatible pair.",
    "progress_signal": "Witness labels plus a checked final exhaustion proof certify the parameter family. For a counterexample, retain one explicit pairing and a checked UNSAT proof forbidding equal ordinary colors at distance one and equal strong colors at distances one or two in its original line graph."
  }
]
