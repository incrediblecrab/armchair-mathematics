[
  {
    "idea": "Compress the binary affine-fit error into coarse dyadic detail coefficients, bounding all finer scales unconditionally.",
    "why": "Highest promise: directly targets the log's preferred missing estimate. Projection identities are moderate-cost; the required signed Möbius cancellation remains open.",
    "compute": "For a parent interval of length L, prove that merging its child affine fits increases error by L times the squared midpoint-value jump divided by 16, plus L^3 times the squared slope jump divided by 192. Stop at H=2^floor(3j/4) for X=2^j. Prove the remaining leaf error is at most XH^4/20, leaving only O(X^(1/4)) signed detail coefficients. Recover the missing continuation-helper sources before invoking that bridge.",
    "progress_signal": "Lean verifies the X=4 regression: both child errors are 1/24 and the root detail vanishes. Substantive arithmetic progress requires a uniform Oε(X^(4+ε)) bound on coarse detail energy, not further unsigned estimates."
  },
  {
    "idea": "Optimize a two-column shifted reciprocal-zeta Gram energy instead of controlling either column separately.",
    "why": "Promising weakening of the Mertens-energy target: bounded least eigenvalues suffice, even when individual energies diverge. Finite updates are inexpensive; uniform control is difficult and unproved.",
    "compute": "For h=2πi/log 2, form G[j,k]=1/(2(j+k−α)), Y[j,l]=(1/ζ(2j+lh))/(2j), and K_N=Y*G⁻¹Y for l=0,1. Prove K_(N+1)−K_N=r*r/d with d>0, then use nested compact subsets of the unit sphere to extract one fixed bounded-energy combination from a uniform least-eigenvalue bound. Start at α=3/4 with certified Dirichlet-series tails.",
    "progress_signal": "A formal bounded-combination continuation lemma, followed by an analytic bound uniform in N. Finite eigenvalues alone are only lower-bound evidence."
  },
  {
    "idea": "Poissonize a dyadically masked Möbius sum to continue only a centered reciprocal second difference.",
    "why": "Merges all masked-Poisson variants. Endpoint vanishing matches the binary-grid mechanism, and recurrent sampling nonzeros recover information lost by differencing. The Mellin and Landau bridges are substantial; the signed negative-part estimate remains open.",
    "compute": "Set τ=2π/log 2 and U(x)=Σ μ(n)(2−2cos(τ log n))(1−exp(−x/n²)). Prove on 1/2<Re z<1 that its Mellin transform is Γ(1−z)/z times [2D(2z)−D(2z+iτ)−D(2z−iτ)], where D=1/ζ. Verify the odd-index pairing identity and the truncation error ≤4x/N. Independently certify ζ(σ±iτ)≠0 for 1/2≤σ≤1.",
    "progress_signal": "The decisive new estimate is ∫_X^(2X) max(−U(x),0) dx ≪ε X^(5/4+ε), taking the negative part after summation. A transform identity or finite zero-free check alone does not supply it."
  },
  {
    "idea": "Express the even-node energy of the dyadic reciprocal second difference in orthogonal Newton coefficients.",
    "why": "Directly connects two existing approaches without requiring ordinary Mertens-energy bounds. The first algebraic check is cheap; coefficient summability and reciprocal continuation are high-cost.",
    "compute": "Take a_n=μ(n)(1−n^(−h))² and c_k=Σ a_n n⁻²(1−n⁻²)^k, with h=2πi/log 2. At α=3/4, prove the two-node Gram energy equals 5|c_0|²/8+13|c_0+9c_1|²/512. Derive higher projection rows using shifted Jacobi polynomials with weight u^(1−α).",
    "progress_signal": "A uniform summability estimate for the squared orthogonal coefficients as matrix size grows. Positivity or exact evaluation of finitely many energies does not establish continuation."
  },
  {
    "idea": "Strengthen logarithmic even-node Pick tests by subtracting certified boundary data.",
    "why": "A relatively inexpensive finite refutation search with a stronger necessary condition than constant-shift tests. It avoids a Hadamard product, but needs formal bounded-symbol and positive-harmonic bridges.",
    "compute": "For B=pickZetaB, certify |ζ(1/2+it)|<5 on 14≤|t|≤15. This permits the boundary minorant g=log 8 there and zero elsewhere. At x_j=2j−1/2 subtract p_j=(2 log 8/π)(atan(15/x_j)−atan(14/x_j)) from h_j=−log B(2j), and interval-test [(h_j+h_k−p_j−p_k)/(2j+2k−1)] for j,k≤8.",
    "progress_signal": "A rational vector with a rigorously negative quadratic form, together with the conditional positivity theorem. A positive finite matrix is not evidence sufficient to prove P."
  },
  {
    "idea": "Combine a derivative at s=2 with exact even-node values in one logarithmic Pick matrix.",
    "why": "Lowest-cost distinct finite test: all numerical inputs lie in the absolutely convergent region. It tests mixed constraints absent from value-only matrices, although a negative result is speculative.",
    "compute": "Set a=log(96/π²), b=log(1920/π⁴), d=−3ζ′(2)/ζ(2), and r=2/5. Certify the determinant of [[2a,d,a+b],[d,2a,d+r(a+b)],[a+b,d+r(a+b),2b/(1−r²)]]. Enclose d=3Σ Λ(n)/n² using tail ≤3(log N+1)/N.",
    "progress_signal": "A certified negative principal minor plus the positive-real kernel implication would refute P. A positive determinant closes only this particular test."
  },
  {
    "idea": "Use local contour resolvent matrices after excising disks containing certified critical-line zeros.",
    "why": "A more expensive but local refutation route: residue calculus replaces the missing global Hadamard bridge. Removing certified zeros exactly can prevent their positive contributions from masking an anomalous packet.",
    "compute": "Formalize the contour integral of (ζ′/ζ)(z)/[(s_j−z)(conj(s_k)−1+z)], with kernel poles outside the region and negatively oriented excision boundaries. First verify the Gaussian-rational toy pair ρ=3/4+iT, τ=1/4+iT at anchors 2+iT and 2+i(T+1): its residue matrix has determinant −16384/3264625.",
    "progress_signal": "A certified negative quadratic form for an actual zeta contour packet with validated boundary nonvanishing. The toy determinant only checks normalization and detection."
  },
  {
    "idea": "Test positive-real logarithmic constraints using compactly supported splines and finite prime-power sums.",
    "why": "Merges the compact-support proposals. This avoids Euler-product truncation inside the critical strip and global zero-product formulas. Formal continuation of the averaged identity is the main analytic cost.",
    "compute": "For real f with autocorrelation C, prove at β>1 that the normalized average of −log|B(β+it)| against |f̂(t)|² equals log(4)C(0)+∫₀∞[e^(−v)C(0)+(e^((1−β)v)−2e^(−βv))C(v)]dv/v−Σ_(p,k) p^(−kβ)C(k log p)/k. Under P justify continuation to β=3/4. Test three interior hat functions on a four-cell grid of length log 6; only prime powers 2,3,4,5 contribute.",
    "progress_signal": "A negative interval-certified spline form and a Lean proof that P forces its nonnegativity. Continuing the prime series term by term is not a valid substitute."
  },
  {
    "idea": "Deflate exact certified boundary zeros before constructing Hardy polynomial fits.",
    "why": "Potentially improves finite fitting without changing interior zeros. Cost is moderate to high because exact zero certificates and quotient-energy bounds are required; rounded zero factors are inadmissible.",
    "compute": "With h(t)=fract(exp t), f(t)=1−h(t)+∫₀ᵗh(v)dv and Ug(w)=s∫₀∞g(t)e^(−st)dt, prove the divided-difference identity for g(t)=|ρ|²∫₀∞e^(−ρv)(f(t)−f(t+v))dv when Re ρ=1/2. Establish Ug=(F(w)−F(u))/(1−conj(u)w), u=1−1/ρ, and the squared tail bound 36|ρ|⁴e^(−T). Only then specialize to certified ζ(ρ)=0.",
    "progress_signal": "Certified deflated fits improve the available energy bounds. Proving P still requires residual energies tending to zero, not merely a better finite fit."
  },
  {
    "idea": "Replace the folded Hadamard-sum bridge by a local-pole criterion using eventual filtered Hankel positivity.",
    "why": "A reusable structural route beyond the already-positive seven-moment boxes. Local principal-part subtraction may avoid a global product theorem, but proving eventual positivity for actual zeta moments remains an entirely separate open target.",
    "compute": "First verify the exact masking example: for m_k=Σ v^(k+1) over v∈{2,i,−i,1/4} and p(x)=x−2, the filtered form T_n(p)=Σ p_i p_j m_(2n+i+j) equals 8(−1)^n+(49/64)16^(−n). Then formalize polynomial annihilation of finitely many nearer poles and a Cauchy bound for the remainder.",
    "progress_signal": "A Lean theorem deriving critical-line location from eventual nonnegativity for every real polynomial filter. Neither the toy witness nor existing low-degree positive boxes establish that hypothesis."
  }
]
