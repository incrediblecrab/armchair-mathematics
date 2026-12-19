{
  "action": "deepen",
  "reason": "Every remaining (4,9) colouring on 28 vertices must have a degree-16 vertex other than 28. The red degree sum is at least 420, but if all other degrees were at most 15, then d_R(28)≤14 would give a sum of at most 419. This gives a forced search pivot rather than another restricted family.",
  "hypothesis": {
    "idea": "Anchor the search at the first degree-16 vertex v. Its red neighbourhood splits into two blue 8-cliques, with a perfect red matching between them.",
    "why": "Read the 16 neighbours in cyclic order starting just after v. An increasing red two-edge path among them would close through v to form a red MC₄. Thus every red edge goes from a source to a later sink. Each class has size at most eight, since a blue 9-clique contains AP₉, so both have size eight. The induced red bipartite graph has independence number at most eight; by König’s theorem it has a perfect matching. Hence every prefix of the source/sink word has at least as many sources as sinks, leaving only 1,430 words.",
    "compute": "Enumerate those words and all 16 cuts restoring the original linear order on the neighbours. Discard a cut if its forced blue edges already contain AP₉. For each survivor, solve for the placement of v and the 11 outside vertices, leaving every permitted source-to-sink edge free. For each outsider x, require its red neighbours in N(v) to lie on just one open arc between v and x: a common red neighbour on each arc gives a red MC₄. Retain the degree-sum bound. Check any 28-vertex witness with the exact copy counters; claim equality only if checked refutations cover every surviving branch."
  }
}
