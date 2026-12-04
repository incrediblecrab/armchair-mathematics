[
  {
    "idea": "Compress each signed Newton–Möbius shell to logarithmically many sums.",
    "why": "This directly targets the cancellation that the unsigned-ray obstruction leaves open. The compression error is small enough unconditionally; only the retained signed sums need an arithmetic estimate.",
    "compute": "For N=2^h, index C_mn=1/(m²+n²−1) and v_n=μ(n) on [N,2N). Take S={N,…,N+h−1} and b=(Cv)|S. Check at N=16 in rational arithmetic, then prove by Cauchy elimination that 0 ≤ vᵀCv−bᵀ(C_SS)⁻¹b ≤ (3/5)^(2h) ≤ 1/N.",
    "progress_signal": "A uniform Oε(N^(−1+ε)) upper bound on the compressed form transfers to the sufficient Newton block estimate. The projection-error bound alone does not."
  },
  {
    "idea": "Test positive-real interpolation of the logarithm using only even zeta values.",
    "why": "This is a low-cost refutation test: a finite negative quadratic form needs neither complex zeta samples nor a Hadamard product. Only necessity of Pick positivity is needed to validate a counterexample.",
    "compute": "Fill B(s)=(s−1)ζ(s)/(4s²) at 1 and prove |B|<1 on Re(s)>1/2 by the floor integral. Set h_j=−log B(2j). Check B(2)=π²/96 and B(4)=π⁴/1920, then enclose the 8×8 matrix K_jk=(h_j+h_k)/(2j+2k−1).",
    "progress_signal": "Under P, −log B has a branch with positive real part and the stated real samples. A rational v with a certified upper bound vᵀKv<0 therefore refutes P. Positive results at finitely many sizes do not prove P."
  },
  {
    "idea": "Merge the Hardy logarithm tests into one radial Toeplitz test, with optional zero-free preconditioning.",
    "why": "The joint test retains correlations lost by scalar bounds and can fail even when every two-index principal minor of the tested matrix passes. Working at r<1 permits explicit tail bounds without first formalizing the limiting Hardy norm.",
    "compute": "Let F(w)=wζ((1−w)⁻¹), filled at zero, G=QF, R=G−1 and b=R−log G, with Q(0)=1 and Q zero-free in the disk. Use the Fourier matrix of |R|²+2 Re b on radius r, computing b from its germ. For G=1−2w, r=9/10 and indices {0,1,4}, verify the normalized determinant −161/10000. Then test F with Q=1 before fitting Q.",
    "progress_signal": "Under P the density equals |G|²−1−log|G|² ≥ 0. A negative rational form for the actual F counts only after enclosing the autocorrelation tail, for example by Cauchy bounds on a larger radius."
  },
  {
    "idea": "Localize the smoothed Möbius primitive before estimating its signed off-diagonal.",
    "why": "This inexpensive reduction removes all widely separated pairs exactly, rather than trying to bound them absolutely. It leaves a specific signed estimate on comparable integers.",
    "compute": "For A(x)=Σ μ(n)(x−n)₊, set H(x)=A(x)−3A(x/2)+2A(x/4). Prove its weight vanishes outside x/4<n<x and verify the finite inverse A(x)=Σ_{j≥0}(2^(j+1)−1)H(x/2^j). Check ∫₄⁸H²=391/6 by piecewise-linear integration.",
    "progress_signal": "Separate the O(X⁴) diagonal on [X,2X]. A one-sided Oε(X^(4+ε)) upper bound on the remaining signed sum transfers through the inverse to the sufficient primitive estimate."
  },
  {
    "idea": "Search for a strict boundary gap using interpolation samples at the height of the candidate rectangle.",
    "why": "This feeds the existing `notP_of_boundary_gap` theorem directly. Unlike a fixed finite set of real anchors, height-matched samples give a geometric interpolation error on a specified box.",
    "compute": "Use f(s)=(s−1)ζ(s)/s², filled at 1, and prove |f|<4. For p_j=2+i(T+j/N), 0≤j<N, verify |(s−p_j)/(s+conj(p_j)−1)|²≤41/65 on [3/4,7/8]+i[T,T+1]. Exact matching gives ambiguity at most 8(41/65)^(N/2); for rounded samples, propagate their intervals rather than using the exact-match bound.",
    "progress_signal": "After rescaling to ζ, certify one interior upper bound strictly below a lower bound on the entire frontier of the same right-strip rectangle. Small sampled values alone are not a witness."
  },
  {
    "idea": "Poissonize the Newton sums and seek a bound only on the negative part.",
    "why": "This changes the missing arithmetic estimate rather than disguising an unsigned bound: positive excursions need not be controlled directly. The cost is a Mellin–Landau continuation argument.",
    "compute": "For S_K=Σ_{k<K}c_k, prove that its Poisson average of mean x is A(x)=Σ μ(n)(1−exp(−x/n²)). Establish ∫₀∞ A(x)x^(−z−1)dx=Γ(1−z)/(zζ(2z)) first on 1/2<Re(z)<1, where absolute interchange is justified.",
    "progress_signal": "The target is ∫_X^{2X}max(−A(x),0)dx ≪ε X^(5/4+ε) on every dyadic shell. With that estimate, Landau’s real-singularity theorem can be applied to the positive part; the Mellin identity alone gives no extension."
  },
  {
    "idea": "Fit the reciprocal at even integers and target subpower interpolation norm instead of vanishing fit error.",
    "why": "A hypothetical zero forces a quantitative polynomial lower bound on the fit norm. This merges the reciprocal interpolation proposals around one finite Pick test and one asymptotic target.",
    "compute": "Use w_j=1−1/(2j), y_j=1/F(w_j), and let M_N be the least supremum norm of an analytic interpolant. Certify the two-node matrix [(M²−y_j y_k)/(1−w_jw_k)] positive definite at M=5/4 using y₁=12/π² and y₂=120/π⁴. Then prove the Blaschke bound for (1−w)(1−Q_N F).",
    "progress_signal": "Show that a right-strip zero ρ forces 2+4M_N ≳ρ N^(Re(ρ)−1/2). A uniform M_N=N^o(1) bound would prove P; feasible small matrices do not establish that growth rate."
  },
  {
    "idea": "Express the weighted Mertens mean square exactly as a supremum of finite Gram energies.",
    "why": "This preserves Möbius signs and connects exact reciprocal samples to the existing dyadic route. Its limitation is explicit: each finite computation gives a lower bound, while the proof needs a uniform upper bound.",
    "compute": "For 1/2<α<1 set y_j=1/(2jζ(2j)) and G_jk=1/(2j+2k−2α). Check the first two elimination pivots at α=3/4 are 2/5 and 32/1053. Prove sup_N yᵀG⁻¹y=∫₁∞ M(⌊x⌋)²x^(−2α−1)dx, including the infinite case, by polynomial moment uniqueness after t=1/x.",
    "progress_signal": "Bound the Gram energies independently of N for α arbitrarily close to 1/2. That supplies the missing dyadic mean-square estimate; numerical stabilization does not."
  },
  {
    "idea": "Detrend the Möbius primitive on two incommensurable shell grids.",
    "why": "Subtracting the best affine fit can greatly reduce a shell residual. Unlike single-grid centering, the two-grid proposal has a mechanism to rule out poles, but it requires two uniform arithmetic estimates.",
    "compute": "On [4,8], verify that the minimizing line is 1/4−3(t−4)/2 and its squared residual integral is 1/12. For X=b^j and b=2,3, prove that the second shift difference with step 2πi/log b annihilates s(s+1) times the shell Mellin integral of every affine function.",
    "progress_signal": "Obtain Oε(X^(4+ε)) residual bounds on both grids. Then formalize why the resulting two holomorphic second differences preclude a reciprocal-zeta pole: its dense translates cannot lie in a finite union of discrete pole sets."
  },
  {
    "idea": "Transport Hurwitz zero packets by contour moments, accounting explicitly for boundary crossings.",
    "why": "Packet moments survive interior collisions, unlike individual-root tracking. This ranks last because the known box provides a calibration, not a counterexample, and a new packet needs certified contour bounds.",
    "compute": "On [−1/2,3/2]+i[12,27], certify endpoint boundary nonvanishing and recover N(1/2)−N(1)=1: the factor 2^s−1 contributes exactly 4πi/log 2. Require the transport to reproduce that net crossing before applying it to an unclassified packet.",
    "progress_signal": "At the ζ endpoint of a reflection-invariant two-root packet, enclose the power sums p_j of u=−i(s−1/2). A strict upper bound 2p₂−p₁²<0 certifies an off-line pair; the calibration count does not."
  }
]
