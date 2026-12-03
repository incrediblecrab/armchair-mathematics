[
  {
    "idea": "Certify contours with the block Dirichlet series for D(s)ζ(s), where D(s)=(1−2^(1−s))(1−2^(−s)).",
    "why": "This uses the verified residue identities, avoids the unfinished Mellin integral, and evaluates ζ up to a factor that never vanishes in the open critical strip.",
    "compute": "Combine the k=2,4 jumps to get the repeating block (1,−2,1,0). Express each block as a double integral of the second derivative of x^(−s), then continue the grouped identity from Re(s)>1. First certify the tail from block 16 on 1/2≤Re(s)≤3/4, |Im(s)|≤2: it is at most 6(65^(−5/2)+65^(−3/2)/6)<1/400.",
    "progress_signal": "A Lean tail bound gives a reusable contour evaluator. On a new right-strip rectangle, nonzero winding of the truncation and a boundary modulus strictly above the tail would prove ¬P; zero winding excludes only that rectangle."
  },
  {
    "idea": "Detect an off-line pair in one disk crossing the critical line, rather than isolating either zero separately.",
    "why": "For H(u)=ξ(1/2+i(T+u)), a quadratic approximation can certify two interior zeros and exclude the real diameter. Alternatively, if the argument principle counts exactly two zeros, their contour power sums distinguish an off-line pair from two line zeros.",
    "compute": "Check both tests on H(u)=(u²+t²)((u+2)²+t²), t=1/20, |u|≤1/10. The error from q=4(u²+t²) is at most 33/6400, below both the diameter minimum 1/100 and the circle minimum 3/100 of |q|. For the enclosed roots, p₀=2 and 2p₂−p₁²=−1/100, where pⱼ is the sum of their jth powers.",
    "progress_signal": "On an actual ξ disk of radius <1/2, either a Rouché count with a zero-free diameter or a certified count of two with 2p₂−p₁²<0 gives a right-strip zero by symmetry. The toy disk checks the signs and margins only."
  },
  {
    "idea": "Certify a critical-line zero and exclude off-line neighbors in the same disk by contraction.",
    "why": "This has a concrete ζ target and needs only local derivative bounds. Uniqueness forces the zero to be fixed by s↦1−conj(s); reflection without conjugation would not preserve the disk.",
    "compute": "At c=1/2+14.1347i and radius 1/100, try to certify |ζ(c)|<1/1000, |ζ′(c)|>1/2 and sup|ζ″|<20. Then s↦s−ζ(s)/ζ′(c) moves the center by <1/500 and has Lipschitz constant ≤2/5, so it maps the closed disk into itself.",
    "progress_signal": "The three enclosures and the zero-set symmetry yield one exact line zero and no other zero in the disk. If only exclusion is needed, a strict sign for Im(F′) throughout a box suffices for a completion F real on the critical line."
  },
  {
    "idea": "Recenter the residue fit at the tested height and combine all bounded Mellin evaluations in one Gram matrix.",
    "why": "In weight x^(2a−1)dx, fit the unit target K_z=√(2Re(z)−2a)x^(conj(z)−2a). Distinct zeros ρ with Re(ρ)>a force squared error at least 1−∏ρ|(ρ−z)/(ρ+conj(z)−2a)|². Taking a=1/2 and z=1+iT removes the absolute-height penalty; taking a<1−Re(ρ) admits the reflected zero too.",
    "compute": "Prove the k=2 Mellin identity first by pairing eta terms; dilation by d∈(0,1] multiplies the transform by d^s. Check the two-node Gram projection exactly: it gives 336/625 for a=1/2, z=1, ρ=3/4±i, and 711/2080 for a=1/4, z=1/2 at 2/3+i and its reflection.",
    "progress_signal": "With the Mellin bridge proved, a certified dilated fit of x^(−14i) with squared error <2/5 excludes 3/4≤Re(s)<1, |Im(s)−14|≤1/2. A proof of P would require exclusions covering the entire right strip."
  },
  {
    "idea": "Bound the whole Taylor tail in the Cayley disk using one real ξ value.",
    "why": "For X(w)=ξ(1/(1−w))/ξ(1) with nonnegative Taylor coefficients, one real evaluation controls every point on a circle. This supports both zero-free disks and positive zero counts without sampling ζ on the contour.",
    "compute": "Prove |X(w)−S_N(w)|≤(r/R)^(N+1)(X(R)−S_N(R)) for |w|≤r≤R<1, R>0. For the actual ξ, fill its removable singularities before normalizing and prove coefficient nonnegativity. The first disk then needs only S₀=1 and X(5/6)=4π³/63<2.",
    "progress_signal": "Those ξ-specific steps certify nonvanishing on |w|≤5/6. A positive polynomial zero count transferred by Rouché inside the unit disk would prove ¬P; zero counts would prove P only on radii exhausting the disk."
  },
  {
    "idea": "Turn one shifted Li coefficient into a finite zero certificate using a bound on |X|.",
    "why": "If X is zero-free on |w|<r and |X|≤M there, Carathéodory's estimate on log X gives rⁿ|aₙ₋₁|≤2n log M for X′/X=Σaⱼwʲ. Unlike a positive Li prefix, a strict violation is decisive and needs no Hadamard product.",
    "compute": "Prove the analytic inequality, then test X=(1+4w²)(1+w²/4)/(1−w)⁴ at r=3/4. Here M=X(r)=949 and a₁₁=4−2(2¹²+2⁻¹²); check (3/4)¹²|a₁₁|>192>24 log 949.",
    "progress_signal": "The model validates the certificate. For the normalized ξ, a rigorous upper bound M and one coefficient enclosure violating the inequality would prove ¬P after the ξ–ζ zero correspondence."
  },
  {
    "idea": "Test coefficients of ξ′/ξ centered at s=2, where the prime-power series converges absolutely.",
    "why": "Under P, the reflection-paired product gives Re(D)≥0 on Re(s)>1/2 for D=ξ′/ξ. Hence every nonconstant coefficient of D((2+w)/(1−w)) has modulus ≤2D(2). The arithmetic is accessible at 2; the costly step is the product implication.",
    "compute": "For one factor 1/(s−ρ), check that coefficient n≥1 is −3q^(n−1)/(2−ρ)², q=−(1+ρ)/(2−ρ). On Re(ρ)=1/2 its modulus equals 2Re(1/(2−ρ)). The first actual enclosure to try is |3D′(2)| versus 2D(2).",
    "progress_signal": "A strict violation for any coefficient, together with the formal product bound, proves ¬P. Passing finitely many checks does not prove P."
  },
  {
    "idea": "Test positive semidefiniteness of zero-moment matrices rather than signs of individual Li coefficients.",
    "why": "Under P, folding ξ(1/2+z)=F(z²) yields Hankel matrices of positive moments; second differences of the Li coefficients yield Toeplitz matrices of circle moments. Either can detect a quartet that passes scalar prefix tests, but both need a ξ product identity.",
    "compute": "After removing any central zero, set mⱼ=(−1)ʲ[yʲ](F′/F). For the folded quartic verify m₀m₂−m₁²=−16t²/(1+t²)⁶. Independently test the Toeplitz version at t=1/10: with bₙ=λₙ₊₁−2λₙ+λₙ₋₁, λ₀=0 and λ extended evenly, the vector (5,−6,5) gives −144131675/119823157 for (bᵢ₋ⱼ).",
    "progress_signal": "A proved positive-moment representation under P and a certified negative quadratic form for actual ξ would prove ¬P. Neither toy violation supplies the latter."
  },
  {
    "idea": "Search for a negative Weil explicit-formula quadratic form built from the residue multipliers.",
    "why": "Under P the zero-side matrix is a Gram matrix. Compact support makes the prime sum finite, but this route has the highest formalization cost: the explicit formula and rigorous archimedean bounds are both essential.",
    "compute": "Start with k=2, g(u)=max(1−20|u|,0), b=g*g. Verify b(0)=1/30 and support in [−1/10,1/10]. For h(u)=3b(u)/4−(b(u−log 2)+b(u+log 2))/(2√2), only prime power 2 contributes, with prime term (log 2)/60.",
    "progress_signal": "The exact prime term checks normalization before any matrix search. Only a strictly negative enclosure for the complete quadratic form, including all non-prime terms, could contradict P."
  }
]
