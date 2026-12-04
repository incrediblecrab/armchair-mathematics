[
  {
    "idea": "Test the first degrees where the t-linear term can change the sign. Take μ=(7,4,2,1), k=3,…,10, and all λ dominated by μ with λ₃≥3. Search k≤d<2k.",
    "why": "Writing [s_λ]J_μ=B₀(q)+tB₁(q)+⋯, only B₀ and B₁ contribute in this window. Prioritize λ for which B₀ starts late: the first negative term of qᵏB₁ then competes with little or no accumulated positive contribution from B₀.",
    "compute": "Set W_ρ=P_ρ(q,0), obtained in Schur coordinates from the Kostka–Foulkes coefficients K_{λ′,ρ′}(q). Differentiating (2.1) at t=0 inserts E=p₁∂/∂p₁, since only parts of size one contribute to the derivative. Thus ∂ₜJ_μ|₀=−(Σ_{leg(c)=0}q^{arm(c)})W_μ−Σ_{ν<μ}([W_ν]EW_μ)W_ν. Compute E by removing and adding one box in Schur coordinates, then use unitriangular conversion back to W. Work modulo q²⁰ throughout; extract B₀,B₁ and multiply B₀+qᵏB₁ by (1−q)⁻¹⁴.",
    "progress_signal": "A negative coefficient at a recorded (λ,k,d) with d<2k is already exact: no omitted t-layer can reach it. If none occurs, the entire specified degree window is excluded, not just the leading term."
  },
  {
    "idea": "Search just inside two simultaneous support boundaries. For k=3,4 take μ=(2k+2,k+2,k+1,k,k−1,…,1), n=|μ|, and λ′=(n−r−s,r,s), with r+s in {k+6,k+7} and s in {3,4}.",
    "why": "Macdonald duality gives ωJ_μ[X;q,qᵏ]=J_{μ′}[AₖX;qᵏ,q], where Aₖ=1+q+⋯+q^{k−1}. In three variable blocks, at least k+5 boxes of μ′ lie below row k and must use the last two blocks; two boxes lie below row 2k and must use the last block. The proposed targets sit one or two boxes inside both bounds, where the signed Schur extraction has few surviving weights.",
    "compute": "Form F=J_{μ′}[Aₖ(1+y+z);qᵏ,q]. Branch backwards through the z and y blocks by the one-variable Macdonald horizontal-strip rule, discarding states with z-degree>s or total removed size>r+s. Evaluate the remaining shape on Aₖ by the principal-specialization cell product used in the proof of Theorem 6.1. Extract [y^{r+1}z^s](1−y)(1−z)(y−z)F/(1−q)ⁿ. Only 11 removed boxes are needed even at k=4; use exact series modulo q⁸¹ for a bounded first run.",
    "progress_signal": "Record the first nonzero degree and the minimum coefficient through degree 80 for each target. A negative integer after the three-variable alternant and normalization certifies failure; a negative branching or alternant summand does not."
  },
  {
    "idea": "Test rectangular inputs at k=3 by extracting a central weight. Take μ=(m,m,m), m=7,8,9, and λ=(m−1,m−2,m−3,δ), where δ is (4,1,1), (3,2,1), or (2,2,2).",
    "why": "In three variables P_μ=(y₁y₂y₃)ᵐ, so the projection requires only one constant term, not a Macdonald basis inversion. At k=2 the finite Macdonald weight cancels every cross-block denominator in the Schur alternant; at k=3 it does not. The three tails keep the same first three rows while changing which signed terms contribute to the central weight.",
    "compute": "Put Y=(y₁,y₂,y₃), Z=Y+qY+q²Y, and Δ=∏_{i≠j}∏_{a=0}²(1−qᵃyᵢ/yⱼ). By Macdonald Cauchy and finite-variable orthogonality, the requested polynomial is ∏_{c∈μ}[arm(c)+1+3leg(c)]_q times CT((y₁y₂y₃)^(−m)s_λ[Z]Δ)/CT(Δ). Compute s_λ[Z] by Jacobi–Trudi over the integers. Homogeneity permits setting y₃=1, leaving only two Laurent variables. Multiply by the cell product before exact polynomial division by CT(Δ).",
    "progress_signal": "Inspect every coefficient of the nine exact quotients. Report (m,δ,d,value) for a negative coefficient; otherwise these nine triples are settled in all degrees."
  }
]
