{
  "action": "deepen",
  "reason": "Rectangles of width three are the first rectangles with non-hook targets that survive the equal-prefix reduction. Dual Cauchy turns their entire search into a constant term in two independent variable ratios, making it practical to test growing size and k together.",
  "hypothesis": {
    "idea": "Test λ=(3^a) against every μ=(2^b,1^(3a−2b)), 0≤b≤⌊3a/2⌋. These are all the targets not already reduced by equality in the first row.",
    "why": "By dual Cauchy, the monic transition coefficient is the coefficient of P_{λ′}(x;t,t^k) in P_{μ′}(x;t,0). In three variables P_{λ′}=(x₁x₂x₃)^a, so finite Macdonald orthogonality extracts this coefficient without triangular inversion.",
    "compute": "Set Δ=∏_{i≠j}∏_{s=0}^{k−1}(1−t^s x_i/x_j) in three variables. Compute C_k exactly as (∏_{j=0}²∏_{r=1}^a [kj+r]_t)·CT[(x₁x₂x₃)^(−a) P_{(3a−b,b)}(x;t,0) Δ]/CT[Δ], using q-Whittaker branching for the numerator. Cross-check a≤4 against the existing data, then scan every b for 5≤a≤20 and k∈{2,3,4,a−1,a,a+1}. Require exact polynomial division and inspect every coefficient of the quotient; independently reproduce any negative entry by Pieri inversion."
  }
}
