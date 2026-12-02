[
  {
    "idea": "Exhaust the sole remaining (4,15) profile by joining two independently certified interiors.",
    "why": "This has the highest payoff: a negative result closes the entire order for k=4. The four-arc matching forces every heavy witness to have L⊆Y or R⊆X, so a mask of witnessed arcs is sufficient information to exchange between interiors.",
    "compute": "Fix the matching, a 12-edge heavy forest Y→X, and the exceptional X vertex. The seven X vertices have outdegree 4 and indegrees 6,5,5,5,5,5,5; the eight Y vertices have degree pair (out,in)=(5,4). Enumerate loopless interiors with those margins. Require both external neighborhoods of every nonempty subset of each shore to have size at least four. Mark e on the Y side if deleting it drops an out-boundary below four; mark it dually on X for an in-boundary. Join masks by union, retaining the actual interiors.",
    "progress_signal": "A 12/12 union gives one adjacency to verify on all 576 deletion sets, with a three-vertex separator for each heavy arc. A replayable maximum below 12 across all forest, matching, and exceptional-vertex orbits excludes (4,15). No counterexample is currently certified."
  },
  {
    "idea": "Apply the tight-interface join to the surviving (3,14), t=3 cases, starting with the spread-excess splice.",
    "why": "The splice is a cheap explicit slice outside the concentrated-excess exclusion. The same pure-side test then covers the remaining asymmetric forests without assuming that either interior is the transpose of the other.",
    "compute": "For the slice, take two copies of rows [10,73,56,3,97,22,52]. In each direction splice tails (0,1,3) to opposite heads (2,4,5,6) with binary margins (2,2,2) and (2,1,1,2). Switch three distinct X→Y arcs against three distinct Y→X arcs into same-shore arcs, rejecting loops, duplicates, and heavy cycles. For full coverage enumerate the remaining (x,y,h)=(7,7,10),(7,7,11),(6,8,11) orbits up to reversal, with all admissible degree margins. With the three-matching fixed, join pure-side witness masks as at (4,15), using boundary threshold three.",
    "progress_signal": "Require 10/10 or 11/11 heavy witnesses in one completion and all 106 connectivity checks. Record maxima separately for the splice and the full orbits; failure of the splice does not exclude the spread-excess profile."
  },
  {
    "idea": "Split the (3,14), h=11, t=4 search into a planted mixed-witness branch and a pure-witness-only branch.",
    "why": "The fourth interface arc permits a mixed cut, but equality determines much of that cut before either interior is chosen. This subsumes the marked self-converse, one-switch, and asymmetric P6∪P5∪P3 templates without imposing their symmetries.",
    "compute": "Use seven X of degree (out,in)=(3,4) and seven Y of degree (4,3). Enumerate four-edge interfaces of matching number at least three. For a mixed root choose nonempty A=L∩X, B=R∩Y and separator parts S_X,S_Y totaling two. Partition the interface into 3−|S_X| arcs leaving A with distinct heads and 3−|S_Y| entering B with distinct tails; forbid A→B. Enforce N⁺_{D[X]}(A)=S_X, N⁻_{D[Y]}(B)=S_Y, and exactly one heavy L→R arc. Solve all remaining witness and degree constraints on one adjacency. Separately test completions in which pure-side marks cover all eleven arcs.",
    "progress_signal": "Track joint coverage, not the number of arcs supported by separate completions. An 11/11 passer needs all 106 deletion checks. Only exhaustion of both branches excludes the profile."
  },
  {
    "idea": "Factor the (4,17) one-gateway search after fixing every arc incident with the gateway.",
    "why": "For a mixed heavy witness, L∩X and R∩Y need eight boundary incidences. The separator and gateway supply at most four, and the three interface arcs cannot count twice. Thus every witness is visible in Y∪{g} or X∪{g}, even when the heavy arc meets g.",
    "compute": "Use eight X of degree (4,5), eight Y of degree (5,4), and g of degree (5,5), in (out,in) order. Fix a three-matching X→Y and a 16-edge heavy forest on tail copies Y∪{g} and head copies X∪{g}, forbidding g→g. Prioritize a sole-crossing root with side sizes 6:8 or 7:7, up to reversal; do not require the other witnesses to be balanced. Complete X→X and Y→Y separately and join their pure-side masks. For a marked out-cut, require the deleted arc's head outside both the witnessing set and its remaining out-neighborhood; use the dual condition for an in-cut.",
    "progress_signal": "A 16/16 union must yield reconstructible rows, sixteen three-vertex separators, and strong connectivity on all 834 deletion sets. Report the scope of any negative result by the root and forest orbits actually covered."
  },
  {
    "idea": "Test the bounded four-switch dihedral family at (3,20).",
    "why": "There are only 1,377,810 prescriptions before pruning. The switches preserve all degrees, and the heavy-cycle obstruction from the earlier twin construction can be checked before connectivity.",
    "compute": "In each of two layers on the order-ten dihedral group use right multipliers T={r,r²,s}; add y_g→x_g. At four distinct indices a choose b∈aT and c with as∈cT. Replace x_a→x_b and y_c→y_as by x_a→y_as and y_c→x_b. Reject duplicates. Contract the original heavy matching in the undirected heavy graph and require the four added edges to form a forest, rejecting parallel edges. For each survivor check all 211 deletion sets and collect the heavy strong bridges of each surviving digraph.",
    "progress_signal": "The union of bridge sets must cover all 14 heavy arcs of the same strong passer. Save the four switches and one deletion set per covered arc; a maximum below 14 excludes this family."
  },
  {
    "idea": "Search the six normalized two-sheet path bases at (3,16) before attempting larger lifts.",
    "why": "These are not the excluded four-sheet lifts. The seven heavy arcs form a spanning tree downstairs, leaving only 21 independent binary choices per base after sheet relabeling.",
    "compute": "On four X and four Y use y_i→x_i for all i, y_i→x_(i+1) for i<3, and x_i→y_i for i<3. Start each shore as a bidirected clique; omit x_i→x_p(i) and y_i→y_q(i) for i<3, where p is a fixed-point-free bijection onto {1,2,3} and q deranges {0,1,2}. Set heavy sheet bits to zero and enumerate the other bits. Reject a signing if a heavy arc has three internally disjoint base bypasses all of even parity. Directly test the surviving lifts.",
    "progress_signal": "Require all 137 deletion checks and a two-vertex separator after deleting one representative of each of the seven heavy arc orbits. Sheet exchange supplies the other seven certificates; surviving the parity filter alone proves nothing."
  },
  {
    "idea": "Test both bipartite contraction families with one exact expansion-and-matching algorithm.",
    "why": "Expansion and edge criticality can be tested before choosing a contraction. This rules out a completion immediately if its nonessential edges cannot all belong to one allowed perfect matching.",
    "compute": "First use cells of sizes (6,5),(5,6),(5,5), arbitrary internal edges, and cyclic forward port matchings of sizes 4,3,3. Second use 18 vertices per shore, eight of degree 4 and ten of degree 5, with exactly two disjoint low–low edges. On high vertices use two disjoint squares, each with a fresh length-three path attached at each of two adjacent vertices; fill only low–high pairs. For shore size n require |N(U)|≥|U|+3 for every left U with 1≤|U|≤n−3. Mark lr if l∈U for a tight U and r has no other neighbor in U. Seek a perfect matching containing every unmarked edge, avoiding degree-4/degree-4 pairs, and using one square edge per square in the second family.",
    "progress_signal": "For every nonmatching edge e, its tight U gives exactly two external neighbors after deletion, not three: the separator is M⁻¹(N_{B−e}(U))∖U. Save B, M, and the tight sets; verify the contracted digraph on 137 or 172 deletion sets."
  },
  {
    "idea": "Use restricted (3,28) lifts before the unrestricted 37-bit lift search.",
    "why": "A base exclusion does not exclude a lift: a bypass may end on the wrong sheet. The restricted lift costs only 30 switch triples per base completion and plants a witness for the switched heavy arc.",
    "compute": "For strong (3,14) completions of the reported P5∪P4∪P3∪P2 forest with its three-matching, cross the sheets on exactly two matching arcs and one heavy arc. Separately, use base rows [74,137,266,37,42,14,3600,12545,13316,2136,2640,9376,549,4496]; normalize sheet bits on a spanning tree and search the remaining 37 bits. In either family reject a signing if three internally disjoint bypasses of a heavy base arc all have that arc's parity.",
    "progress_signal": "Check all 407 deletion sets upstairs. Require separators for all ten or eleven heavy orbit representatives, respectively, deleting only the representative arc under test. Save base rows and sheet bits so the full adjacency is reproducible."
  },
  {
    "idea": "Test two-shared-vertex cyclic gluings, keeping the planted bridge certificates separate from internal minimality.",
    "why": "Deleting the two gates certifies three heavy bridges at once. The expensive and unresolved part is making every internal heavy arc critical without losing connectivity or creating a (3,3) vertex.",
    "compute": "At n=23 take three optionally reversed copies of seed rows [394,457,56,387,97,22,52,84,100], identify two distinct labels from 0–6 in each copy with common gates, add 7_i→8_(i+1) cyclically, and enumerate spanning thinnings retaining the bridges. At n=26 use gates p∈X,q∈Y and three sectors of four X and four Y each, with two X→Y matching arcs per sector, no other X→Y arcs, and sole intersector arcs y_i0→x_(i+1)0. Enforce degrees (3,4) on X and (4,3) on Y. After gate deletion, require each sector entry to reach every local vertex and every local vertex to reach its exit.",
    "progress_signal": "On each common adjacency verify all 277 or 352 deletion sets and count remaining removable heavy arcs. Only zero, with a separator for every heavy arc and no (3,3) vertex, is a counterexample."
  }
]
