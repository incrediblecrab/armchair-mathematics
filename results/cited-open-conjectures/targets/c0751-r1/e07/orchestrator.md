{
  "action": "deepen",
  "reason": "The A₁/A₉…A₁/A₁₁ searches timed out, but half-integral secants constrain both outer layers before either pencil is enumerated. The constraint uses the full (x,z) cells, so it can reject masks that look compatible in each pencil separately.",
  "hypothesis": {
    "idea": "The two outer-layer masks must have matching squarefree factors over F₂. Use this to parameterize the remaining two-shadow cases rather than searching independent mask pairs.",
    "why": "Write L,M,R for the horizontal cell sets at y=−1,0,1 and D for the apex cell at y=2. For w∈ℤ² outside 2ℤ², a line with horizontal displacement w per two y-layers can join only L to R or M to D; it cannot contain a triple. Thus even N and an even occupied-line count force [X^w]P_{−L}P_R = 1_M(D−w) over F₂, where P_T=Σ_{v∈T}X^v. If M⊆D+2ℤ², the product has only even exponent vectors and is a square. This is necessary, not a certificate of all-even projections.",
    "compute": "Check the middle-cell congruence directly from each shadow. Where it holds, encode P_{−L}=H U² and P_R=H V² up to monomial shifts, tracking shift parity. The four outer x-columns give normalized x-degree three, so U and V have x-degree at most one. Intersect these constraints with both pencil tests. For fixed outer masks, impose all nonhorizontal occupied-line tests jointly over F₂: each middle cell adds one exactly when its line misses the fixed cells. Reproduce the k=5 exclusion as a control, then test k=9,10,11. Certify any survivor by exact counts at generic, single-secant, and cross-product normals."
  }
}
