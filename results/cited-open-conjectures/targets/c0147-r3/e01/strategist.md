[
  {
    "idea": "Test simultaneous box transfers across three dominance boundaries: μ=(3L,2L,L), λ=(3L−2,2L−1,L+1,2), for L=3,…,7 and k=2,3.",
    "why": "Several incomparable intermediate shapes contribute to this Schur coefficient. Their contributions can cancel, yet the three partial-sum deficits are only 2,3,2, so the dominance interval [λ,μ] has at most 36 partitions even at size 42.",
    "compute": "In four variables use the Macdonald operator D=Σ_i (∏_{j≠i}(q^k x_i−x_j)/(x_i−x_j)) T_i, where T_i replaces x_i by qx_i. Solve D P_μ=E_μ P_μ downward in the Schur basis on [λ,μ], starting with coefficient 1 at μ; E_μ=Σ_i q^(μ_i+k(4−i)), padding μ by zero. Obtain each matrix entry [s_η]D s_ν as [x^(η+δ)]Δ D s_ν, with δ=(3,2,1,0) and Δ=∏_{i<j}(x_i−x_j). Multiply [s_λ]P_μ by ∏_{c∈μ}[arm(c)+k(leg(c)+1)]_q.",
    "progress_signal": "Record a negative coefficient only after multiplying by the cell product. A hit gives (L,k,d) and the exact negative integer at q^d; the four-variable alternant also identifies at most 24 monomial coefficients to verify independently by (2.5)."
  },
  {
    "idea": "Test rectangles μ=(h,h,h) at k=3 against eight-part λ, one row inside the nine-row support cutoff. Start with h=5 and λ=(3,3,2,2,2,1,1,1), then scan h=4,5,6 with |λ|=3h and λ₁≤h.",
    "why": "The Macdonald Cauchy identity turns the target into a projection of s_λ on the nine-letter alphabet Z=(y_i,qy_i,q²y_i : i=1,2,3). Columns longer than nine vanish; an eight-cell column has only nine possible fillings. This tests whether the signed projection can outweigh the surviving tableau weights.",
    "compute": "Set W=∏_{i≠j}∏_{a=0}²(1−q^a y_i/y_j), and let CT take the constant term in the three y variables only. By Cauchy and finite-variable Macdonald orthogonality, the normalized Schur coefficient is (∏_{c∈μ}[arm(c)+1+3leg(c)]_q)·CT((y₁y₂y₃)^(−h) s_λ(Z) W)/CT(W): the rectangular P_μ in three variables is exactly (y₁y₂y₃)^h. Cache W and compute s_λ(Z) by dual Jacobi–Trudi, whose determinant has size at most six.",
    "progress_signal": "A negative integer at q^d in the exactly divided polynomial certifies (h,λ,3,d). A negative term of W or of the undivided constant term is not a certificate."
  },
  {
    "idea": "Look for a failure at large k where a new t-degree first contributes. Test μ=(4,3,1) and (4,2,1,1), all λ≤μ, at degrees d=jk+r near the start of each exponent band.",
    "why": "A small-k scan mixes terms from different t-degrees. Once k exceeds the q-degree of the bivariate numerator, those bands separate, and the sign at each chosen offset can be decided for infinitely many k in one exact calculation.",
    "compute": "Compute B=[s_λ]J_μ=Σc_ab q^a t^b once using (2.3), then (2.4) in power sums and ordinary Schur conversion. For nonzero B let A=deg_q B. For each t-degree j in B and r=0,…,A, the coefficient at d=jk+r for every integer k>A is the polynomial F(k)=Σ c_ab binom((j−b)k+r−a+7,7), summing over b<j or b=j and a≤r. The 7 comes from extracting coefficients of (1−q)^−8. Isolate the real roots of each nonzero F and test an integer in every negative interval intersecting k>A.",
    "progress_signal": "An integer k in a negative interval gives the explicit certificate [q^(jk+r)s_λ]J_μ(x;q,q^k)/(1−q)^8=F(k)<0. If none exists, these windows are ruled out for every k>A, not merely for the values sampled."
  }
]
