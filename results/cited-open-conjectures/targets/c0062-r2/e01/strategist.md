[
  {
    "idea": "Test whether large k exposes a negative coefficient already at size 8. Take λ=(5,2,1) or (4,3,1), and every dominated μ with μ₁≥3 and at least four parts.",
    "why": "The paper checked only k≤10. Substituting q=t^k shifts the contribution of q^a by ka degrees. A cancellation that protects positivity for small k need not persist where the next q-degree starts contributing.",
    "compute": "Compute A(q,t)=⟨J_λ(q,t),Q′_μ(t)⟩=Σ A_ab q^a t^b by exact degree-8 Schur conversion using (2.11). The requested degree-d coefficient is Σ_{ka+b≤d} A_ab binom(d−ka−b+7,7). For nonzero A put B=deg_t A. Test k=11 through B+2 directly. For k>B+2, test d=ki+s for 0≤i≤deg_q A and −1≤s≤B+1, skipping d<0. At each fixed (i,s) the summation indices no longer change, so exact univariate root isolation can test the sign at every integer k in this range.",
    "progress_signal": "A negative value gives (λ,μ,k,d) and an exact binomial-sum certificate. If none occurs, the tested degree bands are ruled out for arbitrarily large k, not merely up to another cutoff."
  },
  {
    "idea": "Search two-column targets near a rectangle: λ=(m,4,3,2,1) for 5≤m≤8, n=m+10, and μ=(2^r,1^(n−2r)) with r=floor(n/2) or floor(n/2)−1. Test k=2,3,5.",
    "why": "Equation (7.2) expresses P_μ(t) as a long alternating sum of elementary products. The positivity proof in §7 concerns a different transition matrix. Here the alternating terms are weighted by Macdonald coefficients, and two-letter fillings suffice to compute them even at size 18.",
    "compute": "Let F_j be the coefficient of e_j e_(n−j) in (7.2), and b_μ=∏ᵢ(t;t)_{mᵢ(μ)}. By (2.11)–(2.13) and Macdonald duality, the requested coefficient is b_μ Σ_j F_j R_j/(1−t)^n, where R_j=[x^(n−j)y^j] J_{λ′}[(x+y)/(1−q);t,q]. At q=t^k compute all R_j together by enumerating the 2^n binary fillings of λ′ in the Haglund–Haiman–Loehr formula: a filling with j twos contributes t^(inv+k(n(λ′)−maj)). Perform the final division exactly.",
    "progress_signal": "A negative coefficient after division is a witness; a negative alternating summand is not. Retain the R_j histograms so the witness degree can be checked without repeating the filling enumeration."
  },
  {
    "idea": "Test a two-box transfer across four rows: λ=(r+3,r,r−3), μ=(r+1,r,r−3,2), for r=6,8,10 and k=2,3,5.",
    "why": "Each of the three proper dominance-prefix gaps is exactly two. This allows competing transfers through intermediate rows but keeps the exact extraction to 27 monomials, even for the size-30 example.",
    "compute": "Pad λ with a zero, set y_i=x_(i+1)/x_i, and use (4.2) with Hall duality. Extract [y₁²y₂²y₃²] from x^(−λ)P_λ(x₁,…,x₄;t^k,t) times ∏_{u∈λ}[k arm(u)+leg(u)+1]_t times ∏_{i<j}(1−x_j/x_i)/(1−t x_j/x_i). Compute the monic Macdonald coefficients by four-variable horizontal-strip branching. Dominance makes all y-exponents nonnegative after removing x^λ, so terms divisible by any y_i³ can be discarded before multiplying.",
    "progress_signal": "A negative t coefficient in the extracted entry gives a certificate consisting of the 27-entry truncated monomial table, the hook product, and the witness degree. No full size-30 transition matrix is needed."
  }
]
