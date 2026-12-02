[
  {
    "idea": "Test two-column covers λ_i ≻ λ_{i−1}, where λ_i=(2^i,1^{d−2i}). For these shapes, failure of a single coefficient tail is a certificate against the full semiring.",
    "why": "The target vanishes at 1_n, so no product consisting solely of normalized Jacks can contribute. A nonzero difference has leading partition of width at least two; multiplying it by any positive-degree generator gives width at least three. Such products cannot occur: the lexicographically largest of their leading monomials has positive coefficient and cannot cancel. The only remaining generators are differences on the two-column dominance chain.",
    "compute": "Take d=6,…,24, n in {ceil(3d/4),d,2d}, and (σ,τ) in {(1/4,1/2),(1,3/2),(4,16)}. Write B_i(t) for the normalized Jack. For max(0,d−n)≤k<i≤floor(d/2), the monic coefficient of m_{λ_k} satisfies K_ii=1 and K_ik=K_{i,k+1}·t(d−2k)(d−2k−1)/((i−k)(1+t(d−i−k))). Normalize using m_{λ_k}(1_n)=n!/(k!(d−2k)!(n−d+k)!), then triangularly expand B_i(τ)−B_{i−1}(τ)=Σ_j c_j B_j(σ).",
    "progress_signal": "Report any negative exact tail Σ_{j≥k}c_j: it is the unique coefficient of B_k(σ)−B_{k−1}(σ) in the adjacent-difference expansion. If every tail is nonnegative, those same tails certify membership for every tested cover."
  },
  {
    "idea": "Look immediately to the right of σ=1 at a branch in dominance order: take μ=(a,2,1) and either λ=(a+1,1,1) or λ=(a,3), for a=3,4,5 and n=d=a+3.",
    "why": "These two incomparable partitions both cover μ. At τ=1 each target D(τ) is itself a Schur difference, but its parameter derivative need not point into the Schur semiring. Testing the derivative can detect an exit too close to 1 for a fixed parameter grid.",
    "compute": "In degree d, form the rational matrix A whose columns are all products of normalized Schurs and Schur cover differences of total degree d. Covers suffice by telescoping. Compute D′(1) from (2.8)–(2.10) over rational dual numbers t=1+ε, ε²=0, differentiating the normalization as well. Solve Aᵀh≥0, h·D(1)=0, h·D′(1)=−1 exactly.",
    "progress_signal": "A feasible h guarantees termination of the search τ=1+2^(−k) for an exact h·D(τ)<0. Report that rational τ and h in the stated basis, with Aᵀh≥0 verified. Infeasibility rules out only a first-order exit for that cover."
  },
  {
    "idea": "At (σ,τ)=(0,1), seek a multiplicative separator in three variables using a cubic with two nonreal roots, rather than evaluating on the nonnegative orthant.",
    "why": "A normalized Schur difference is already nonnegative on the orthant. But assigning rational values to e₁,e₂,e₃ defines a real-valued homomorphism on symmetric polynomials even when the roots are nonreal. If every Muirhead generator through degree d passes this evaluation, every degree-d semiring product passes automatically.",
    "compute": "For d=8,…,12 and u=2^(−k), k=2,…,8, set e₁=3, e₂=3(1−u), e₃=1−3u+v. Impose v²>4u³, so the shifted roots satisfy w³−3uw−v=0 with a nonreal pair. Compute all normalized monomials and their dominance-cover differences through degree d, and all degree-d normalized Schur cover differences. Isolate their real roots in v and test signs on the resulting intervals; the polynomials have degree at most four in v.",
    "progress_signal": "A rational v with every source value ≥0 and one target value <0 gives a certificate consisting of (d,λ,μ,u,v) and exact evaluations. Homogeneity makes the degree cutoff conclusive: generators above degree d cannot affect the target's degree-d component."
  }
]
