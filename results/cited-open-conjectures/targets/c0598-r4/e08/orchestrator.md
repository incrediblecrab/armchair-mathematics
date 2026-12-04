{
  "action": "deepen",
  "reason": "A four-cop counterexample at k=6 must defeat a strategy that parks just one cop, at a maximum-degree vertex v. The robber is then confined to one component H of G−N[v]. If two mobile cops can clear each possible H using even one well-chosen neighbor of v as a shortcut, three cops win. This gives a necessary obstruction on at most |V(G)|−Δ(G)−1 vertices, without choosing a dominating biclique.",
  "hypothesis": {
    "idea": "Test whether every small connected P₆-free component H with c(H)≥3 becomes clearable by two cops after adding a single legal gateway x. Here x touches H, and adding a leaf v adjacent only to x must leave H+x+v P₆-free.",
    "why": "In an actual counterexample, for every v there must be a component H for which every gateway fails this test: with v guarded, the two mobile cops can reposition after seeing which component contains the robber. Exhaustively excluding obstructions through order h would therefore imply |V(G)|≥Δ(G)+h+2.",
    "compute": "Start with Petersen, the 13-vertex core, and Graph II. For each H enumerate nonempty masks M=N(x)∩H. Reject M if it meets an induced P₄ of H in just one endpoint: prepending v,x gives an explicit P₆. Check H+x for induced P₆s as well. For each surviving mask run the exact two-cop fixed point with cops on H+x and robber restricted to H. Extend to a complete census of small P₆-free H with c(H)≥3 before claiming an order bound. A surviving mask is a search seed, not a counterexample; use it to root a full-graph search requiring unrestricted three-cop evasion."
  }
}
