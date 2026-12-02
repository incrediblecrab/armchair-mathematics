{
  "action": "deepen",
  "reason": "The logged rooted fragment gives an exact constraint: attaching it at x forbids C and D from both appearing in the closed neighbourhood N[x]. This makes it practical to search many simultaneous attachments, starting with 14-vertex cubic kernels just beyond the bridge-closure census.",
  "hypothesis": {
    "idea": "Some bridgeless cubic kernel has an edge subset S such that subdividing each edge in S once, at x_e, leaves no packing colouring satisfying the neighbourhood constraint at every x_e. Attaching one copy of the logged fragment at each x_e would then give a counterexample.",
    "why": "The profile 1103 permits a C root whenever C is absent from N[x]. Profiles 0121 and 1021 permit a low root of the opposite colour to x whenever D is absent from N[x]. Conversely, every logged non-C root has D within distance one, so if N[x] contains both C and D, no profile works. These extensions work simultaneously: distinct fragment roots are at distance at least three, and none of the chosen profiles puts D at a root.",
    "compute": "Search edge subsets of simple bridgeless cubic kernels on 14 vertices, then 16. Use SAT over subdivision choices: for each colourable choice, retain its vertex labels, assign labels to unused potential subdivision vertices, and block every choice for which those same labels remain valid. Check distances in the selected subdivision, not the kernel. For any infeasible choice, record the kernel and S, expand all fragments, and produce a checked UNSAT proof for the ordinary full colouring CNF with no neighbourhood constraints added."
  }
}
