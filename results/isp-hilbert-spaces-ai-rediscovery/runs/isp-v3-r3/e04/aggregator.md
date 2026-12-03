[
  {
    "idea": "Separate two fixed vectors by the cost of approximate preimages. Set Jₙ(v) = inf_y (‖v−pₙ(T)y‖² + λₙ‖y‖²).",
    "why": "Low cost and applicable even when every pₙ(T) has dense range. √Jₙ is a 1-Lipschitz seminorm, and testing with Sy gives Jₙ(Sv) ≤ ‖S‖²Jₙ(v) whenever ST=TS. Thus {v : Jₙ(v)→0} is closed and invariant without taking any weak operator limit.",
    "compute": "On the bit shift take pₙ(z)=zⁿ and λₙ=aₙ². For Bₙ=Tⁿ(Tⁿ)*, check Bₙ ≤ (aₙ₊₁/a₂)²I at site −1 and Bₙ ≥ (aₙ₋₁/4)²I at site 2. Substitution in Jₙ(v)=⟨λₙ(Bₙ+λₙI)⁻¹v,v⟩ gives limits 1 and 0 on unit vectors at those sites.",
    "progress_signal": "Beyond the shift model, find one fixed v≠0 with lifts satisfying pₙ(T)yₙ→v and √λₙ‖yₙ‖→0, while Jₙ(u) stays positive for another fixed u. The minimal-vector normalization already supplies the latter anchor."
  },
  {
    "idea": "Average projections onto finite Krylov windows over their right endpoints.",
    "why": "Moderate cost, with no spectral restriction on T. For P[a,b] projecting onto span{Tʲu : a≤j≤b}, let Q average L consecutive right endpoints. Window inclusion gives TQT* ≤ ‖T‖²(Q+I/L). Consequently every weak operator limit has invariant range closure.",
    "compute": "For Volterra, compute the residual entry on tʳ,tˢ by a Hilbert Gram matrix Schur complement: it is (r+s+1)⁻¹ times the product of (j−r)(j−s)/((j+r+1)(j+s+1)) over a≤j≤b. For b=2a−1 through 2a−2+⌊√a⌋, the limit is 4⁻⁽ʳ⁺ˢ⁺¹⁾/(r+s+1), identifying the limiting Q as multiplication by 𝟙_[1/4,1].",
    "progress_signal": "For another operator, it suffices to bound just two fixed-vector Gram entries along the same windows: ⟨Qv,v⟩→0 for v≠0 and liminf ⟨Qw,w⟩>0. Identifying the entire limit is unnecessary."
  },
  {
    "idea": "In the injective dense-range quasinilpotent case, fix the dual vector and test a normalized second moment.",
    "why": "Low cost: quasinilpotence already gives the required ratio subsequence. For unit v, put sₙ=‖(T*)ⁿv‖ and xₙ=Tⁿ(T*)ⁿv/sₙ². Then ⟨v,xₙ⟩=1 and |⟨v,Tᵏxₙ⟩|≤‖Tᵏ⁻¹‖sₙ₊₁/sₙ for k≥1. Only boundedness of xₙ on that subsequence is missing.",
    "compute": "At site 0 of the bit shift, ‖xₙ‖²=E[qₙ⁴]/E[qₙ²]²≤1/(1−p), while sₙ₊₁/sₙ≤aₙ₊₁/(aₙ√(1−p))→0. More generally, if v is a common unit eigenvector of all Tⁿ(T*)ⁿ, then xₙ=v exactly.",
    "progress_signal": "Prove the moment bound ⟨Bₙ²v,v⟩≤C⟨Bₙv,v⟩² on ratio-small indices without a common eigenvector. Any weak limit x then gives the nonzero noncyclic vector Tx, with v annihilating its orbit."
  },
  {
    "idea": "Search for bounded commuting polynomial or rational filters with a nonzero limit of nondense range.",
    "why": "A low-cost model test distinguishes valid weak-limit reasoning from the excluded diagonal argument. A fixed nonvanishing coefficient and ‖FᵢFⱼ‖→0 as min(i,j)→∞ give a nonzero weak operator limit F with F²=0 by successive limits. Alternatively, Fₙ*z⇀0 for a fixed z≠0 already forces nondense range.",
    "compute": "For Volterra take convolution with the probability density hₙ(s) proportional to s²ⁿ(1−s)ⁿ on [0,1]. This is a contraction and an exact polynomial in V. Its anchor ⟨Fₙ1,1⟩=(n+1)/(3n+2) tends to 1/3. The product norm is at most the sum of the two kernel masses on [0,1/2]; the beta mean and variance bound each mass by 4(2n+1)/(3n²).",
    "progress_signal": "Produce filters outside the convolution model with both a surviving coefficient and an independent range or mixed-product estimate. A bound on Fₙ² alone does not suffice under weak convergence."
  },
  {
    "idea": "For commuting Gramians, use the polar unitary to transport spectral supports.",
    "why": "Moderate cost but a concrete subclass theorem. Write T=DU for injective dense-range quasinilpotent T, with D=(TT*)¹ᐟ² and U unitary. A projection 0<E<I commuting with D and satisfying UEU*≤E gives the invariant subspace EH.",
    "compute": "Let α=Ad U and A₀=W*(Bₙ), where Bₙ=Tⁿ(T*)ⁿ. From Bₙ₊₁=Dα(Bₙ)D, regularize on both sides by (D²+tI)⁻¹ᐟ² and pass strongly to α(Bₙ). This gives α(A₀)⊆A₀, so the increasing join of α⁻ʲ(A₀) is abelian and normalized by U.",
    "progress_signal": "In that join, the forward sum of a wandering projection misses its predecessor. An atom must wander: a period-d atom would make Tᵈ on its range a positive scalar times Uᵈ, contradicting quasinilpotence. This isolates the diffuse case without wandering projections rather than claiming to resolve it."
  },
  {
    "idea": "Accumulate Krylov constraints against one residual, charging each seed for its incremental projection loss.",
    "why": "Finite tests are inexpensive and apply to arbitrary T. For bounded seeds xₙ with a fixed positive linear anchor, successively adjoin Tᵏxₙ, 0≤k≤n, to F. The residuals (I−P_F)u converge in norm by nesting. If their limiting norm is positive, their limit annihilates the orbit of a nonzero weak cluster point of the seeds.",
    "compute": "For unit u let r=(I−P_F)u, let Z have columns (I−P_F)Tᵏxₙ, and put b=Z*r. The exact squared loss is b*(Z*Z)†b, including singular blocks. For Volterra with u=1 and first seed √3 t, the block spans t,t² and spends 8/9 of the budget.",
    "progress_signal": "Exhibit an infinite anchored seed schedule with a proved cumulative loss strictly below 1. In the stated benchmark all subsequent blocks together must spend strictly less than 1/9; separate single-window distance estimates do not show this."
  },
  {
    "idea": "Track low-singular-value projections of consecutive powers on the input side.",
    "why": "Moderate cost; this uses Cₙ=(Tⁿ)*Tⁿ rather than the output residuals. For Pₙ=𝟙_[0,bₙ](Cₙ), the identity T*CₙT=Cₙ₊₁ gives ‖(I−Pₙ)TPₙ₊₁‖≤√(bₙ₊₁/bₙ). If this tends to zero, the fixed space ker(I−Q) of a weak limit Q of Cesàro averages is T-invariant.",
    "compute": "On the bit shift set bₙ=2^(−2n(n−1)). At site j≥0 the multiplier Cₙ/bₙ equals 2^(−4jn); at site −r it equals qᵣ²·2^(2r(2n−r−1)) for n>r. Thus Pₙ tends strongly to the nonnegative-site projection and the leakage bound is 2^(−2n).",
    "progress_signal": "Find thresholds beyond this example for which the averaged projection mass tends to 1 on one fixed unit vector but stays below 1 on another along the same subsequence. No projection-valued limit need be assumed."
  },
  {
    "idea": "For nonsingleton spectrum, test for separated local spectra using exact preimages on disks.",
    "why": "This has a short analytic first step and targets a branch the power-ratio tests do not address. If local resolvent domains for x≠0 and a complex-linear functional f≠0 cover ℂ, the scalar resolvent expressions agree on overlaps. Their entire continuation vanishes at infinity, forcing f(Tᵏx)=0 for every k.",
    "compute": "In the eigenvalue-free branch, if (T−cI)ⁿvₙ=x and ‖vₙ‖≤Cr⁻ⁿ, injectivity gives (T−cI)vₙ₊₁=vₙ. The series with coefficients vₙ₊₁ solves (T−zI)F(z)=x on |z−c|<r. Test this and its transpose version on the semicircle multiplier using x supported on [−2,−1] and integration over [1,2]; division by (t−c)ⁿ gives the bounds directly.",
    "progress_signal": "Obtain covering disks with fixed nonzero anchors for a nonnormal operator without starting from known disjoint support subspaces. This is not a proposed route for singleton spectrum."
  },
  {
    "idea": "Apply a polynomial to the weak-limit seed to annihilate its mixed moments, exactly or asymptotically.",
    "why": "The exact test is cheap: for mₖ=⟨e,Tᵏx⟩, dependence of the first r+1 infinite Hankel columns yields q≠0 with e annihilating the orbit of q(T)x. If q(T)x=0 instead, x already generates a nonzero finite-dimensional invariant subspace.",
    "compute": "In the two-site obstruction, m₁≠0 but mₖ=0 for k≥2, so the leading Hankel determinant is −m₁² and q(z)=z² works. For an approximate test on the minimal-vector subsequence, center both weakly convergent sequences and subtract a compact operator to obtain |⟨e,Ax⟩|≤ε²‖A‖ess for A=Tp(T). The factor T matters because only positive-degree diagonal moments are known to vanish.",
    "progress_signal": "Prove one rank bound for all finite truncations, not just small numerical determinants. Alternatively find Aⱼ=Tpⱼ(T) with ‖Aⱼ‖ess→0 and Aⱼx⇀z≠0; applying the bound to TᵏAⱼ then certifies z."
  },
  {
    "idea": "Control the overlap of escaping primal and dual tails instead of requiring both sequences to be norm compact.",
    "why": "This retains the minimal-vector diagonal estimate but adds a checkable hypothesis for passing to weak limits. It does not infer compactness or cross-index orthogonality from commuting Gramians alone.",
    "compute": "From cyclic u build E₀=span{u}, Eⱼ₊₁=Eⱼ+TEⱼ+T*Eⱼ and let Qⱼ project onto successive differences. Prove QᵢTᵏQⱼ=0 for |i−j|>k. After centering the weakly convergent sequences, finite-shell terms vanish, leaving only products of primal and dual tail norms in shells at most k apart.",
    "progress_signal": "Show those overlap sums vanish for each fixed k. A narrower sufficient test is Bₙ=bₙ(D) with every sublevel set a union of uniformly boundedly many intervals: nested spectral-ray vectors are totally bounded by their spectral masses, giving precompact cut vectors and hence precompact filtered residuals."
  }
]
