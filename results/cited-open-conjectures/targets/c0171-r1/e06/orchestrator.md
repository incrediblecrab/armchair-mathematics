{
  "action": "deepen",
  "reason": "Audit coverage before refining the reported minimum. A positive bound on 50 profiles supports the statement only if every possible high-degree boundary falls into one of them or is excluded analytically.",
  "hypothesis": {
    "idea": "Every unarmed vertex v adjacent to an armed root in a smallest counterexample is excluded by the trace and distance-level inequalities.",
    "why": "The adjacent arm tip is at least as far as v from every block center, so v cannot be uniquely farthest. Deleting v preserves connectivity and cannot lower the radius. After the handled even-path exception, minimality therefore forces the strict inequality R(G−v)>R(G), a local constraint at the very vertex whose degree must be at least six.",
    "compute": "Start from the exact deletion constraint: put a_u=1/√d_u and let b_u=1/√(d_u−1) for neighbors of v, b_u=a_u otherwise, on surviving vertices. Then Σ_{uw∈E(G−v)}(b_u b_w−a_u a_w)>a_v Σ_{u∼v}a_u. Re-derive the profile bounds for both long-arm flags without assuming v has maximum degree. Cover all integers r≥3 and 6≤d_v<n≤r² (the last bound follows from R≥√(n−1) and R<r). Prove the unbounded tail exclusions symbolically, then check every remaining profile with exact arithmetic or outward-rounded rational bounds. If coverage fails, report the first uncovered profile and the failed inequality; it is not itself a counterexample."
  }
}
