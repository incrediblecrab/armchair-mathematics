[
  {
    "idea": "Test two boxes inside a dominance boundary at k=2: μ=(6m,4m,2m), λ=(3m+1,3m+1,2m,2m,m−1,m−1), for m=2,3,4.",
    "why": "By (2.1), substituting (1+q)X into s_λ converts its Hall pairing with J_μ into a Macdonald pairing. Pairing successive parts of λ gives B=(6m+2,4m,2m−2), a dominance upper bound for the monomials of s_λ[(1+q)X]. Exactly nine partitions lie between μ and B. This puts sizes 24 through 48 within reach while retaining cancellation absent when B=μ.",
    "compute": "Form S=s_λ(y₁,qy₁,y₂,qy₂,y₃,qy₃). Extract b=[P_μ]S by descending monomial elimination restricted to those nine partitions; obtain the needed monomial coefficients of the monic P rows by three-variable Macdonald branching at t=q². By (1.1), (2.1), and the Macdonald norm formula, the target Schur coefficient is exactly b times ∏_{c∈μ}[arm(c)+1+2leg(c)]_q.",
    "progress_signal": "Expand the product after exact cancellation. A negative integer at a specified q-degree certifies the corresponding (μ,λ,2); a negative term in b alone does not."
  },
  {
    "idea": "Test the degrees where a new power of t first contributes after t=q^k, for every sufficiently large k. Use (μ,λ)=((4,3,2),(3,3,2,1)) and ((5,3,2),(3,3,3,1)).",
    "why": "At q-degree hk+r, the signed t^h layer of the numerator starts contributing while the lower layers have already been summed against (1−q)^(−n). Once k exceeds the numerator's q-degree bound, the normalized coefficient at each such offset is a single polynomial in k. Its sign can be tested for infinitely many k without extrapolation.",
    "compute": "Compute B=[s_λ]J_μ=Σ b_ij q^i t^j by (2.5) on four absolute letters: extract x^(λ+δ) after multiplication by det(x_i^(4−j)), with δ=(3,2,1,0). The major-index bound is A=Σ_i binom(μ_i,2), respectively 10 and 14. For 0≤h≤deg_t B and 0≤r≤A, form Σ b_ij binom(n−1+(h−j)k+r−i,n−1), summing only over j<h or j=h and i≤r. For k>A this is exactly the target q^(hk+r) coefficient. Isolate real roots and test the integer intervals between them.",
    "progress_signal": "A negative interval containing an integer k>A gives k, degree hk+r, and the exact negative coefficient. If none exists, these offsets are ruled out for both pairs for all k>A, not just for sampled k."
  },
  {
    "idea": "Look for a failure visible near q=1 even when the value at q=1 is positive. Test μ=(5,4,2,1) and (5,4,3,1), all λ≤μ, and k=3,4,5.",
    "why": "If a Schur coefficient f(q)=Σ a_d q^d has nonnegative coefficients, its centered moments M_j=Σ a_d(d−D/2)^j satisfy M₀,M₂,M₄≥0 and M₀M₄≥M₂² by Cauchy–Schwarz. The last inequality can detect cancellation that the Jack-limit value M₀ misses.",
    "compute": "Set h_c=arm(c)+k(leg(c)+1) and D=Σ_c(h_c−1). Work at q=exp(u) modulo u^5. Orthogonalize the Schur basis in increasing dominance order using (2.1): each power-sum ratio is 1/(1+exp(ru)+⋯+exp((k−1)ru)) for a part r, so there is no singular division at u=0. Multiply the monic P_μ row by ∏_c[h_c]_q as prescribed by (1.1). For each resulting Schur coefficient f, extract M_j=j![u^j]exp(−Du/2)f(exp(u)) for j=0,2,4.",
    "progress_signal": "A negative moment or a negative exact rational value of M₀M₄−M₂² certifies failure for the named (μ,λ,k). Reconstruct the full polynomial only for a flagged triple to identify a negative q-degree. Passing the moment test does not establish positivity."
  }
]
