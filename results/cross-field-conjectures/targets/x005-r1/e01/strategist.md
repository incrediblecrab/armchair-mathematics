[
  {
    "idea": "Give the middle prefix of the paper’s G3 its own colored vertex. Subdivide a2→a3 by p. Now a1, p, and a4 occur exclusively on prefixes 1, 2, and 3, respectively.",
    "why": "The original construction spends four colors distinguishing three prefixes and a fifth guarding a bypass. The subdivision lets three colors identify the prefixes, leaving a fourth for the guard. Whether the suffix can test those identities is the substantive question.",
    "compute": "Keep Figure 3’s three-state controller and the two Eve-only challenge routes from x. SAT-search all disjoint four-color labelings with one or two vertices per color, first on the subdivided graph, then allowing one forward redirection of a post-x Eve edge that preserves both routes. Require every controller-consistent sink path to miss a color. For each of the six prefix/challenge combinations, test the opposite move by backward induction on (vertex, visited mask), allowing Adam unrestricted play thereafter.",
    "progress_signal": "Among labelings where the controller wins, record which pairs of prefixes have opposite forced moves on a common challenge. All three pairs separated certifies the counterexample: output the labeling, controller, and losing-move replies. The number of forced table entries alone is not the criterion."
  },
  {
    "idea": "Look for a three-way incompatibility that no pairwise-conflict triangle detects. Let Eve independently choose a1 or a2, then a3 or a4, before merging at x. The four prefix masks are H0=13, H1=14, H2=23, H3=24.",
    "why": "If H0 cannot share a state with any other row, it consumes one state. The remaining three rows must then share the other state. That can fail even when each pair among those three admits a common winning continuation.",
    "compute": "Synthesize a suffix on x, b1 through b4, a sink, and zero, one, or two uncolored switches; slice by switch count and topological order, with edges and owners variable. For a group B of prefix masks, compute Safe(v,B): one continuation strategy must win for every H in B. For fixed B this is a 16-mask backward DP: with suffix mask T, a sink is safe iff H∪T differs from all four colors for every H in B; use AND at Eve vertices and OR at Adam vertices. Encode these recurrences directly in SAT.",
    "progress_signal": "At x require all singletons safe, all pairs containing H0 unsafe, all other pairs safe, and {H1,H2,H3} unsafe. The singleton DP moves give a winning strategy; the group table excludes every two-state partition without assuming anything about edge updates."
  },
  {
    "idea": "Force a bit to agree at one merge and disagree after a common edge, even though each merge separately admits two states.",
    "why": "Use Eve edges s→ai→x for i=1,2,3, bypasses a1→a4→y and a3→a4→y, and choices x→y or x→r. At x the masks are A=1, B=2, C=3; the bypasses add D=34 and E=14 at y. Write U–V for an unsafe pair under the preceding DP. At x, A–B–C forces A and C to have equal bits. At y, A–D–E–C forces them to have opposite bits. The update on x→y cannot split equal bits.",
    "compute": "Synthesize a shared acyclic tail entered at r or y, using b1 through b4 and at most two extra uncolored switches. Impose the five indicated pair conflicts, unrestricted Adam victory from s, and a partition into two safe groups at each merge separately. Slice by the order of the four b vertices. A seed for y alone is Adam choosing either an Eve fork to {b1,b3}, or b4 followed by an Adam fork to {b1,b3}; both exits then visit b2 and stop. Let those edges vary when fitting r.",
    "progress_signal": "The seed realizes the odd conflict path at y while A and C can jointly win by skipping b4. The decisive result is realizing the two conflicts at x using the same four b vertices. Output the shared DAG, winning mask-policy moves, and five unsafe-pair DP entries as the certificate."
  }
]
