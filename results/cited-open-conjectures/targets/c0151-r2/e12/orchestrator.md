{
  "action": "deepen",
  "reason": "A counterexample on a fixed template must have a weight maximizer. At that maximizer every occupied type satisfies a degree constraint stronger than bag peeling and sharp on the balanced Turán graph. This targets arbitrary weights on the 51 remaining templates without enumerating weight levels.",
  "hypothesis": {
    "idea": "Test whether the 11-type search is exhausted by restricting to weights x with (1−x_i)d_i>9/16 for every occupied type, where Σx_i=1 and d_i=Σ_j A_ij x_j. In particular, every occupied type must have weight strictly below 1/4, since d_i≤1−x_i.",
    "why": "Set B=diag(√x)A diag(√x), F=tr(B₊²), and g=3/4. At a maximizer on its support, ∂F/∂x_i=2(B₊²)_ii/x_i and homogeneity gives u=(B₊²)_ii=x_i F. Motzkin–Straus gives λ_max(B)≤g. In the spectral measure at coordinate i, the positive mass is at least u/g² and the positive first moment is at least u/g. Since B_ii=0, the negative first moment has the same magnitude. Cauchy–Schwarz therefore gives x_i d_i=(B²)_ii≥u/(1−u/g²). Thus F>g² forces (1−x_i)d_i>g².",
    "compute": "Clip each template simplex using rational tangent bounds for d_i>9/[16(1−x_i)]; route boundary supports to the smaller-template checks. On surviving cells, test rational PSD corrections using exact quadratic bounds, allowing optional edge deletions in the residual rather than assuming monotonicity. For any apparent violation, extract integer bag sizes, certify the clique number, and isolate the positive quotient roots until their squared lower endpoints, counted with multiplicity, exceed 9n²/16."
  }
}
