{
  "action": "deepen",
  "reason": "The failed three-partition test discarded information: two vertices assigned the same color can have different neighborhoods on a triangle. Retaining all seven neighborhood types gives a stronger spectral certificate, exact on balanced complete tripartite graphs and applicable beyond KG(7,2).",
  "hypothesis": {
    "idea": "Let d=2m/n² and t=tr(A³)/n³. Test whether every K₄-free graph with d>4/9 and t>d³−(d−4/9)^(3/2) has a triangle T whose neighborhood-type quotient Q satisfies s⁻(Q)≥d−4/9.",
    "why": "Both filters are necessary for a violation: writing M=s⁻(A)/n², a violation gives M<d−4/9, while t≥(λ₁/n)³−M^(3/2) and λ₁/n≥d. Partition vertices by N(v)∩T; there are at most seven cells because G is K₄-free. For nonempty cells set Qᵢⱼ=1ᵢᵀA1ⱼ/(n√(|Cᵢ||Cⱼ|)). This is an orthogonal compression of A/n, so interlacing gives M≥s⁻(Q). One qualifying triangle therefore proves (3) for that graph.",
    "compute": "Start with the explicit eight-cell obstruction, then test all triangle types on concentrated KG(7,2) blow-ups and other dense K₄-free cores. Compute quotients directly from integer cell sizes and isolate roots for borderline comparisons. If the criterion survives, seek a proof by averaging PSD corrections constant on the seven cells: their squared-norm bounds depend only on a rooted triangle and two additional sampled vertices. If every triangle fails on an example, compute the full spectrum before treating it as evidence against (3)."
  }
}
