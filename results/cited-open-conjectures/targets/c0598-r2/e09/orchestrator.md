{
  "action": "team",
  "reason": "A retraction removes the disconnected residual cases at order 23 without enumeration. This leaves three disjoint searches, one of which can reuse the order-14 catalog.",
  "hypothesis": {
    "idea": "In a smallest k=6 counterexample, no component C of G−N[g] can be won by two cops. This holds for every guard g and every component, not just for one component per guard.",
    "why": "Map C to g and fix every other vertex. Every exit from C lies in N(g), so every robber move projects to a legal move or pass on the connected graph G−C. By minimality, three cops win there. If projected capture is not actual capture, a cop is at g and the robber is in C. Keep that cop at g: any exit loses immediately, so the other two cops can deploy in C and win. At order 23 the remaining maximum-degree branches have residual order 14 or 15. Since one component must have order at least 13, a disconnected residual has a component of order at most two, contradicting the retraction argument.",
    "compute": "Test three connected residual branches in parallel: (1) Δ(G)=8, |R|=14, reusing the catalog but including internal degree 8 and the relaxed completion bounds; (2) Δ(G)=7, |R|=15, Δ(R)≤5; (3) Δ(G)=7, |R|=15, Δ(R)∈{6,7}. Discard residuals that two cops win, then screen compatible entrance types and completions. For any survivor, output adjacency, certify induced-P₆ exclusion, and solve the unrestricted three-cop game with passes and repeated positions. Report incomplete branches separately from exclusions."
  }
}
