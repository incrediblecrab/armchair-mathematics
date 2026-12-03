{
  "action": "deepen",
  "reason": "The evidence favors positivity, but the growing three-gap family remains untested. One four-variable computation per source can test both the proposed target and nearby asymmetric targets.",
  "hypothesis": {
    "idea": "Test λ=(3r,2r,r,0) against every partition μ of 6r whose three prefix gaps Δ_i=Σ_{j≤i}(λ_j−μ_j) lie in [0,r]. The target (2r,2r,r,r) has Δ=(r,r,r), but a negative coefficient could occur off that diagonal.",
    "why": "In four variables the Hall–Littlewood coefficient extraction has a factor spanning all three gaps. Its signed contribution overlaps those spanning one or two gaps. Testing the whole box avoids assuming cancellation is strongest at the symmetric corner.",
    "compute": "Set z_i=x_{i+1}/x_i and z_{ij}=z_i⋯z_{j−1}. By the raising-operator formula for Q′_μ, the exact normalized P_μ coefficient is [z^Δ](x^(−λ)J_λ(x;t^k,t)/(1−t)^(6r))∏_{i<j}(1−z_{ij})/(1−t z_{ij}). Dominance makes all z exponents nonnegative, so truncating each at r loses nothing in the box. Start with r=2,…,8 and k in {2,3,4,r,r+1,2r+1}; scan every t degree. If those pass, recover the bivariate numerators for the smallest unresolved box and test the large-k breakpoint regions. Verify any negative at explicit (λ,μ,k,d) by independent triangular conversion into the Hall–Littlewood P basis."
  }
}
