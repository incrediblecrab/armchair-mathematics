{
  "action": "team",
  "reason": "Only one branch remains at order 23 for k=6. It splits exhaustively by the maximum degree of the connected 15-vertex residual H: at most 5, exactly 6, or exactly 7.",
  "hypothesis": {
    "idea": "Every residual in these three branches either loses to two cops on H or cannot support seven entrances that preserve both P₆-freeness and evasion.",
    "why": "Fix a cop at the degree-seven vertex g. If one entrance lets two mobile cops catch a robber confined to H, that win survives adding the other six entrances: the cops can ignore them, and a robber entering N(g) is captured on the next move.",
    "compute": "Assign one degree branch to each worker. For each two-cop-resistant H, enumerate nonempty footprints T of size at most six. Reject T if it meets an induced P₄ in just one endpoint: prefixing that path by g and the entrance gives an induced P₆. Apply the one-entrance game test, then assemble surviving footprints into seven-entrance multisets, allowing repeats and enforcing degree budgets at both ends. Test entrance adjacencies for P₆-freeness and prune partial layouts on a fixed-guard win. For any survivor, return explicit adjacency, an exhaustive induced-P₆ check, and an unrestricted three-cop evasion certificate covering every opening and every legal cop move."
  }
}
