[
  {
    "idea": "Look for a Schur component that vanishes at q=1 but survives at q=2. Test μ=(4^r,1^3) for r=3,4 and k=−1,−2, with every λ strictly below μ in dominance.",
    "why": "A polynomial with nonnegative coefficients cannot vanish at 1 unless it is identically zero. Thus a zero in the Jack limit is useful even when no Jack coefficient is negative.",
    "compute": "Write m=−k, B=Σᵢ iμᵢ, F_m=q^(mB)J_μ(x;q,q^(−m))/(q−1)^|μ|, and C_λ(q;m)=[s_λ]F_m. At q=1, C_λ(1;m) is a polynomial in m of degree at most n=|μ|, by expanding the shifted numerator to order n at q=1. Interpolate from m=−1,…,−(n+1), where (2.1) has positive Jack parameter −1/m and the normalized factor in (1.1) tends to ∏_c(m(leg(c)+1)−arm(c)). Only for zeros at m=1,2, compute C_λ(2;m) by interpolating integral J_μ(2,t) before substituting t=2^(−m); (2.5) bounds its t-degree by B.",
    "progress_signal": "One explicit (μ,m,λ) with C_λ(1;m)=0 and an exact nonzero value of C_λ(2;m) certifies failure for every q-shift. A zero at both points is inconclusive."
  },
  {
    "idea": "Test whether the known contributions from Schur shapes of length at most four exceed the entire five-variable principal specialization. Use μ=(r+3,r+2,r+1,r), r=3,4,5, and m=r,r+1.",
    "why": "This isolates the untested length-five sector without first expanding it. In four variables, removing r full columns reduces every needed coefficient to the single size-six shape (3,2,1).",
    "compute": "Set A₅=(1,q^m,q^(2m),q^(3m),q^(4m)), D=Σ_(i,j)∈μ(j−1), and [h]_q=(q^h−1)/(q−1). The evaluation product in the proof of Theorem 6.1 gives F_m[A₅]=q^(m(B−n)+D)∏_(i,j)∈μ[ m(6−i)−j+1 ]_q. Obtain all length-at-most-four coefficients C_λ from P_μ(x₁,…,x₄)=(x₁x₂x₃x₄)^r P_(3,2,1)(x₁,…,x₄), retaining μ’s integral factor from (1.1). Subtract Σ_{ℓ(λ)≤4} C_λ s_λ[A₅] from the product, evaluating the Schur specializations by hook-content.",
    "progress_signal": "A negative coefficient of the residual is an exact certificate: the residual is precisely the length-five sum, and each s_λ[A₅] has nonnegative coefficients. A nonnegative residual does not clear the individual length-five components."
  },
  {
    "idea": "Search long hook targets at the edge of their possible first-row lengths for μ=(r+3,r,r−2), r=5,6,7, and m=2,3. Test every hook at once, prioritizing first parts near min(μ₁,3m).",
    "why": "These targets are invisible in a three-variable Schur expansion, but evaluation on the virtual alphabet 1−z isolates them exactly. The cutoff 3m comes from the three source rows, not from a guessed degree window.",
    "compute": "Invert horizontal Pieri at generic parameters on partitions with at most three parts to express J_μ in products of at most three one-row functions g_j from Lemma 3.6. Cancel before specializing t=q^(−m). The lemma gives Σ_j g_j[1−z]u^j=∏_{h=1}^m(1−q^(−h)u)/(1−zq^(−h)u); hence g_j[1−z] is divisible by z^max(0,j−m). Form F_m[1−z]/(1−z) exactly. Its coefficient of z^(n−a) is (−1)^(n−a) C_(a,1^(n−a)), and the divisibility excludes a>3m.",
    "progress_signal": "Record (μ,m,a,d) and the negative integer [q^d]C_(a,1^(n−a)) after removing the alternating hook sign. If none is negative, the same calculation clears every degree of every hook target for those nine source shapes and parameters taken in pairs."
  }
]
