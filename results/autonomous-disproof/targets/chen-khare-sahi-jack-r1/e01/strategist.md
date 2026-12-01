[
  {
    "idea": "A width-three obstruction gives an explicit counterexample: n=5, σ=1, τ=3/2, λ=(3,2), μ=(3,1,1).",
    "why": "The target vanishes at 1, so every product in a degree-five representation must contain a difference. All generators have positive lexicographic leading coefficient, and leading partitions add under multiplication. Thus no summand can have leading first part greater than 3: the largest such leading monomial could not cancel. Every nonzero Schur difference has leading first part at least 2, so each eligible product contains exactly one difference.",
    "compute": "Write Qκ=Pκ/Pκ(1). Use the multiplicative specialization φ(e_j)=1 for 1≤j≤5. Through degree five, φ(sκ)=1 for columns and 0 otherwise, so φ is nonnegative on normalized Schurs and nonpositive on their dominance differences. Hence φ≤0 on every eligible product. To compute the target, φ(p_r)=(-1)^(r-1); equivalently, apply the evaluation formula in Proposition 3.12 at virtual rank −1 and multiply by (-1)^|κ|. This gives φ(Qκ(τ))=∏(τ−c)/(5τ+c), over boxes (i,j) with c=j−1−τ(i−1).",
    "progress_signal": "Exactly, φ(Q_(3,2)(3/2))=−1/11305 and φ(Q_(3,1,1)(3/2))=−1/3230. Their difference is +1/4522, contradicting the required nonpositive sign. This certifies failure in the semiring itself."
  },
  {
    "idea": "Test whether rank-four plateau covers leave the Schur semiring as τ decreases from ∞: take σ=1, λ=(r+1,r,r−1,0), μ=(r,r,r,0), for r=2,3.",
    "why": "With E_j=e_j/binom(4,j), the endpoint difference factors as E_3^(r−1)(E_2 E_1−E_3). Pieri puts this in the Schur semiring. The factorization gives a specific candidate boundary point where a finite-τ perturbation could point outside.",
    "compute": "Let F(t) be the normalized difference at τ=1/t. Compute F(0) and F′(0) exactly by the triangular Jack recurrence. In degree 3r, enumerate products of normalized Schurs and Schur dominance-cover differences. Solve the rational linear feasibility problem h(g)≥0 for every such product g, h(F(0))=0, h(F′(0))=−1.",
    "progress_signal": "A feasible h guarantees h(F(2^−k))<0 for sufficiently large k. Evaluate successive k exactly and report τ=2^k, h, and the negative pairing. Infeasibility rules out this first-order obstruction for the tested cover."
  },
  {
    "idea": "Look for a rank-three counterexample at σ=0, τ=1 using a rational specialization that is nonnegative on all relevant Muirhead generators but negative on a Schur difference.",
    "why": "Schur dominance differences are already known to be nonnegative on the positive orthant. A cubic with a nonreal conjugate pair is outside that theorem, yet its elementary coefficients still define a real multiplicative evaluation of every symmetric polynomial. Only generators through the target degree need to pass the sign test.",
    "compute": "Set e_1=3, e_2=3u, e_3=v. Scan u=i/128, v=j/128 with 0≤j≤i≤128, retaining points where z³−3z²+3uz−v has negative discriminant. For each degree d=6,…,10, use Newton identities to check all normalized monomials and all monomial dominance-cover differences through d. At surviving points evaluate the degree-d normalized Schur cover differences by Jacobi–Trudi, using rational arithmetic throughout.",
    "progress_signal": "A rational (u,v) passing every generator check but giving a strictly negative Schur difference is a certificate without product enumeration: multiplicativity handles products, telescoping handles non-cover differences, and homogeneity excludes higher degrees."
  }
]
