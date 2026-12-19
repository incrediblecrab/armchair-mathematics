{
  "action": "deepen",
  "reason": "The threshold proof gives a way to locate exact quadratic ties rather than sample them. At a tie, every threshold cut realized on an open cell must be tight. Swapping the order of two projected points then constrains the pinned block P. This targets the first unresolved higher-order term.",
  "hypothesis": {
    "idea": "After aggregating equal slopes, quadratic ties can have nonzero P entries only on reciprocal-slope triples. Test whether perturbing several such triples together gives a positive fourth-order coefficient.",
    "why": "Use A(p)=(p²,2p,0) and B(q)=(1−q²,0,2q) from the threshold proof. If their connecting line contains no third distinct point, choose a projection tying just these two at their common threshold. Perturb the projection and threshold to realize all four cuts with other bits fixed. The mixed difference of their tight cut slacks is ±2P_pq: the R and S terms cancel. Thus P_pq=0. For pq≠0 the line meets each parabola's plane only at its endpoint, so the cubic term pᵀPq vanishes. For p≠0 and q=0, the only possible third point is A(−1/p); the Bob case is symmetric.",
    "compute": "Verify the four-cut argument including duplicate slopes. Then take pinned slope lists containing 0 and two reciprocal pairs per side, starting with {0,1,−1,2,−1/2}. Impose exact quadratic equality in the zero-sum column/row ray LP, retaining the allowed P entries rather than assuming a CHSH decomposition. Use W=diag(1,t)/√(1+t²) and pinned transverse coordinates t(p+tδp), t(q+tδq). Align free settings exactly and optimize the t⁴ coefficient, including the slope corrections δp,δq. If positive, convert to a finite rational tilt, enumerate β_C over signs, and compare the squared Frobenius norm exactly."
  }
}
