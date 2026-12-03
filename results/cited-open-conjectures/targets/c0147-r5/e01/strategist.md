[
  {
    "idea": "At k=2, test the nearly rectangular Schur targets λ=(m,m,m,m) and (m+1,m,m,m−1) for μ=(2m−2,m+2,m), with m=5,6,7.",
    "why": "For these balanced targets, Schur extraction subtracts nearby monomial coefficients. A negative term could survive that subtraction even when every monomial coefficient inspected is positive. Four variables retain the desired Schur coefficients exactly.",
    "compute": "Set δ=(3,2,1,0), Δ=∏_{i<j}(x_i−x_j), and L_c=arm(c)+2(leg(c)+1). Use the Macdonald branching rule on interlacing partitions to compute the monomials needed for [x^(λ+δ)] Δ P_μ ∏_c[L_c]_q. Use exact series through degree D=Σ_c(L_c−1); the alternant requires at most 24 monomials per target.",
    "progress_signal": "Record (μ,λ,2,d,value) for any negative coefficient of q^d in the normalized alternant. A negative summand before alternation is not a certificate."
  },
  {
    "idea": "Test arbitrarily large k at the degrees where a new t-layer starts contributing. Take μ=(6,4,3,1) and λ=(4,3,3,2,2) or (4,4,2,2,2).",
    "why": "After t=q^k, a numerator term q^i t^j first contributes at degree kj+i. The coefficients near these thresholds can be tested for every sufficiently large k without expanding a polynomial of degree proportional to k.",
    "compute": "Write [s_λ]J_μ=Σ b_ij q^i t^j. Equation (2.5) bounds i≤24 and j≤27, so one exact five-variable branching computation at t=q^25 recovers b_ij as the coefficient of q^(i+25j) in the unnormalized numerator. For d=rk+u, 0≤r≤27 and |u|≤24, compute Σ b_ij binom(d−i−kj+13,13), summing only over i+kj≤d. For k≥49 the included terms are fixed, so each sum is a polynomial in k of degree at most 13.",
    "progress_signal": "Use exact real-root isolation to find any integer k≥49 where a sum is negative. Substituting that k into the binomial sum gives the explicit degree and signed integer certificate. If none are negative, these threshold windows are ruled out for all k≥49, not just sampled k."
  },
  {
    "idea": "Look for a moment obstruction in tall shapes μ=(4,3^r,2,1), with r=3,4,5 and k=3,4, scanning all λ≤μ.",
    "why": "A Schur coefficient F(q)=Σ a_d q^d can be positive at q=1 and still contain a negative a_d. If all a_d≥0, its moments M_j=Σ a_d d^j must make the matrix (M_{i+j}) for 0≤i,j≤2 positive semidefinite.",
    "compute": "Set q=exp(h), t=exp(kh). Use (2.1) to form the Schur Gram matrix on the dominance ideal below μ via symmetric-group characters. Solve for the monic P_μ through h^4, then multiply by the normalized cell product from (1.1). For each resulting Schur coefficient F, extract M_j=j![h^j]F(exp(h)). The solve is regular at h=0 because the limiting power-sum norms are z_ρ k^(−ℓ(ρ)).",
    "progress_signal": "A negative principal minor is an exact obstruction even if F(1)>0. For that pair, rerun the same Gram solve as a series at q=0 to identify a specific negative a_d. Passing the moment test alone is not evidence that every coefficient passed inspection."
  }
]
