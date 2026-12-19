{
  "action": "deepen",
  "reason": "Search at k=6 without prescribing a core or bank. Two stationary cops give a structural constraint that can generate candidates before an expensive three-cop game test.",
  "hypothesis": {
    "idea": "Search for a P₆-free graph in which every vertex pair has an induced C₄, C₅, or C₆ anticomplete to it, and every single vertex has an induced P₅ anticomplete to it.",
    "why": "Both conditions are necessary for four cops. If G−(N[u]∪N[v]) is chordal, guards at u,v confine the robber to one chordal component, where a third cop wins. Thus a hole must survive, and a hole of length at least seven contains an induced P₆. Likewise, if G−N[v] is P₅-free, two mobile cops win in the robber’s component by the known k=5 theorem.",
    "compute": "Use bounded-order SAT, starting at 19 vertices and increasing as feasible. Pin an induced P₅ and a vertex anticomplete to it. Lazily forbid each discovered induced P₆; for each deficient pair, require a surviving hole, allowing witnesses for different pairs to overlap. Enforce connectivity, domination number at least four, and the single-vertex P₅ condition. Test survivors by the exact three-cop evasion fixed point, blocking losing candidates up to isomorphism. Report a counterexample only with its adjacency list, zero induced P₆s, and a closed evasion set covering every cop opening; distinguish exhausted orders from timeouts."
  }
}
