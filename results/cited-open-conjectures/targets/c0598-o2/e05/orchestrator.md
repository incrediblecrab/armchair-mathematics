{
  "action": "deepen",
  "reason": "Turcotte and Yvon’s minimum-order theorem already rules out four cops through order 18. Skip the four remaining order-17 searches. At order 19 and above, a necessary condition for indefinite evasion gives a stronger search filter than surviving two turns.",
  "hypothesis": {
    "idea": "Search for a P₆-free four-cop graph by extending a small three-cop graph. For every vertex v of a counterexample, some component of G−N[v] must require at least three cops.",
    "why": "One cop stationed at v prevents the robber from entering N[v] safely. If every remaining component is two-cop-win, the other two cops can walk to a winning placement in the robber’s component and capture. Choosing v of maximum degree Δ leaves only n−Δ−1 vertices. When that number is 10, the component must be the Petersen graph, the unique three-cop graph of order 10.",
    "compute": "Check the precise scope of the published order-19 classification and test any classified candidates directly for an induced P₆. For uncovered cases at orders 19–20, start with the smallest possible residual cores, attach N(v), and reject completions that fail the component condition at any vertex. For each survivor, save its adjacency list, exhaustively test induced P₆ exclusion, and compute the full three-cop evasion fixed point. Only report a counterexample if that fixed point supplies a safe robber start for every opening."
  }
}
