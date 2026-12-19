{
  "action": "deepen",
  "reason": "Order 22 is the first unresolved case for k=6. With one cop guarding a maximum-degree vertex v, the robber is confined to H=G−N[v], but the other two cops can use several neighbors of v together. A win using only some attachments rules out every completion: adding routes for the cops does not give the robber a new legal escape.",
  "hypothesis": {
    "idea": "Every order-22 candidate either violates induced-P₆ exclusion or admits a three-cop win with one cop stationary at v.",
    "why": "Attachments that survive the single-attachment test may be incompatible in pairs. In a smallest counterexample, every neighbor of v must meet H, since otherwise it is dominated by v. Thus a candidate needs a full collection of six or seven compatible attachment masks, not just one.",
    "compute": "For Δ=6 enumerate the 15-vertex cores, including folded ones; for Δ=7 reuse the known fold-free 14-vertex cores and enumerate those of core degree seven. Grow attachment masks subject to degree limits and the induced-P₄ endpoint test, allowing repeated masks. On each surviving pair, then on larger collections as needed, solve the exact two-mobile-cop game with robber moves restricted to H and cop moves allowed through v and the selected attachments. Omit undecided edges between attachments: a cop win still certifies pruning. For survivors, complete those edges and test the finished graph for induced P₆ and unrestricted three-cop evasion over every opening."
  }
}
