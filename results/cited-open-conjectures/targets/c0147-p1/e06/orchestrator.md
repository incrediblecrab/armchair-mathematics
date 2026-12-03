{
  "action": "synth",
  "reason": "The searches favor positivity, but most cover only small k. Combining the stable low degrees, reciprocity, and the exact bivariate numerator could reduce all k to a finite test for each source partition.",
  "hypothesis": {
    "idea": "For each fixed μ, all its normalized Schur coefficients are nonnegative beyond an effectively computable threshold K(μ).",
    "why": "Put F(q,t)=[s_λ]J_μ(q,t) and h_c=leg(c)+1. The specialization P_μ(x;1,t)=e_{μ′}(x) gives F(1,t)=K_{λ′,μ′}∏_c(1−t^{h_c}), with K_{λ′,μ′}>0 for λ≤μ. At d/k=x, the leading term of the exact coefficient formula is therefore k^{|μ|−1} times that Kostka number times the convolution of the interval indicators [0,h_c], evaluated at x. This convolution is strictly positive in the interior of its support. Degrees d<k are controlled separately by the Schur-positive t=0 specialization, and reciprocity handles the upper edge.",
    "compute": "Start with μ=(4,3,2,1) and every λ≤μ. Compute F exactly. On k≤d≤D/2, use the shifted-binomial formula to bound the remainder uniformly by an explicit multiple of k^{|μ|−2}, including at the convolution knots. Obtain a rigorous cutoff, sharpening it interval by interval with exact polynomial inequalities if needed, then test the remaining k exactly. Verify any negative (μ,λ,k,d) independently from (2.1), (1.1), and the SSYT basis change."
  }
}
