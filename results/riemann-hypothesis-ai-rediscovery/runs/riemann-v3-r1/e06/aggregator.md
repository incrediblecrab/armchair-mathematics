[
  {
    "idea": "Center the Möbius residue fit on successive dyadic shells, starting at a cutoff K that also tends to infinity.",
    "why": "The correction h_K(n)=2f_{2K}(n)−f_K(n), with f_d(n)=(n mod d)/d, is zero below K and one on [K,2K). It removes the signed shell mean before squaring and preserves the exact fit below K.",
    "compute": "Set A=Σ_{d<K, d≥1} μ(d)/d and R=1+Σ_{d<K, d≥1} μ(d)f_d−KAf_K. Prove from divisor inversion that R vanishes on [1,K) and equals M(n)−M(K−1)+KA on [K,2K). At K=4, subtracting (9/35)h₄ reduces the shell energy with weights 1/(n(n+1)) from 97/2520 to 1333/44100.",
    "progress_signal": "A bound tending to zero for the sum of the corrected shell variances and the entire remaining tail. Decreasing the energy on the first corrected shell alone is insufficient."
  },
  {
    "idea": "Precondition the Mertens quotient recurrence with signed divisor weights, but reject parity with separate block norms before scaling it up.",
    "why": "Parity reduces each signed quotient-class coefficient to 0 or ±1, removing the log’s fixed-quotient obstruction. Nevertheless, the proposed parity contraction already fails at j=6; this gives a cheap screen for replacement weights.",
    "compute": "For n=64,…,127, the parity column q=32 has squared norm 5 from divisors 2 and 3; column q=16 has squared norm 22 from divisors 4 through 7. Their blocks alone contribute at least 2^(−5/4)√5+2^(−5/2)√22>1 to the proposed test. For replacement weights with λ₁=1 and Σλ_d/d=0, screen the columns using coefficients Σ_{d|j}λ_d before computing full operator norms.",
    "progress_signal": "A signed estimate that retains cancellation between blocks or uses additional structure of the actual Mertens vector, and that closes uniformly in the shell index for every δ>0. The failed parity test is not a lower bound on Mertens energy."
  },
  {
    "idea": "Test the logarithmic coefficients of a Hardy fit directly, starting with Q=1.",
    "why": "For zero-free G=QF with G(0)=1 and E=‖G−1‖² in H², every coefficient of G−1−log G has magnitude at most 2E. This gives a finite refutation test for the actual zeta function without a Hadamard product.",
    "compute": "On |w|=r, prove that |G|²−1−2log|G| and |G−1|² are nonnegative with the same mean E_r. Subtract their nth Fourier coefficients to get rⁿ|[wⁿ](G−1−log G)|≤2E_r. Check the detector on G=1−2w: its sixth coefficient is 32/3, exceeding 2E=8.",
    "progress_signal": "For F(w)=wζ((1−w)⁻¹), filled at zero, certify an energy upper bound and one coefficient exceeding twice it. In the other direction, a uniform coefficient bound would extend the logarithm germ throughout the disk; a finite passing prefix does not."
  },
  {
    "idea": "Apply the dyadic mean-square criterion to the signed primitive A(x)=Σ_{n≤x}μ(n)(x−n).",
    "why": "Smoothing retains cancellation between neighboring Mertens values. A bound ∫_X^{2X} A(x)² dx ≪ε X^(4+ε) on all dyadic shells, for every ε>0, would continue the reciprocal-zeta Mellin integral to Re(s)>1/2.",
    "compute": "Prove Σ_{d≤x}d A(x/d)=x−1 for x≥1. Then use A(n+t)=A(n)+tM(n) for 0≤t≤1 to obtain 3∫_X^{2X}A²=Σ_{X≤n<2X}(3A(n)²+3A(n)M(n)+M(n)²). The exact check at X=4 is 127.",
    "progress_signal": "An all-shell estimate exploiting the signed dilation identity. Formalizing the conditional Mellin implication is useful, but neither it nor more exact shell values supplies the estimate."
  },
  {
    "idea": "Combine the modulus-2 and modulus-3 residue generators, using explicit dilations to remove the parity-only obstruction.",
    "why": "At s*=1+2πi/log 2 the binary multiplier vanishes but the ternary multiplier does not. More generally, the two artificial zero lattices are disjoint away from the removable point s=1. There is also a constructive way to recover the base Hardy function rather than merely checking common zeros.",
    "compute": "First certify (1/3−3^(−s*))ζ(s*)/s*≠0 using 1<log 3/log 2<2 and nonvanishing on Re(s)=1. Then set A_h(s)=∫₀ʰ exp(−(s−1)t)dt and verify A_{u−v}=A_u−exp(−(s−1)(u−v))A_v. Starting with log 2 and log 3, successive subtractions give h=log(256/243).",
    "progress_signal": "Justify the allowed dilation multipliers and prove FA_h/h→F in H² along h→0. This removes the artificial obstruction; approximating 1 with vanishing total error remains a separate requirement."
  },
  {
    "idea": "Use conjugate zero pairs to sharpen Hardy fit bounds, then investigate the exact limiting fit error.",
    "why": "A nonreal disk zero a of F forces a second zero at its conjugate. Together they imply E≥|a|⁻⁴−1 for every normalized fit, stronger than the existing one-node bound and checkable before developing full Hardy factorization.",
    "compute": "Compute the Schur complement at 0 of the Hardy kernel matrix on {0,a,conj(a)} and prove it is |a|⁴. Check exactly that (1+0.03142211)(124/125)⁴<1; using this exclusion requires certifying the reported degree-64 energy bound in Lean.",
    "progress_signal": "First, a certified exclusion for nonreal zeros with |a|≤124/125. Beyond that, ruling out a singular inner factor would identify the limiting normalized energy as (∏|a|)⁻²−1, counting multiplicities; a fixed-degree lower bound cannot establish a positive limit."
  },
  {
    "idea": "Estimate signed Möbius sums for the Taylor coefficients of reciprocal zeta in disk coordinates.",
    "why": "For S(w)=(2+w)/(1−w), the disk maps onto Re(s)>1/2. Bounding the coefficients of 1/ζ(S(w)) at subexponential growth would exclude right-strip zeros without first bounding the full mean square of M.",
    "compute": "Set p_k(x)=[wᵏ]exp(−xw/(1−w)) and b_k=Σ_{n≥1}μ(n)n⁻²p_k(3log n). Prove the series identity on |w|≤1/5 using Σ_k|p_k(x)|5⁻ᵏ≤exp(x/4), which gives truncation error at most 4N^(−1/4) in weighted coefficient norm. Check b₀=6/π² and b₁=−3ζ′(2)/ζ(2)².",
    "progress_signal": "A signed estimate giving limsup |b_k|^(1/k)≤1. The absolute tail bound validates the starting expansion, not its extension to the unit disk."
  },
  {
    "idea": "Test entire zero clusters with local contour moments rather than continuing individual simple Hurwitz roots.",
    "why": "On a pole-free, reflection-symmetric endpoint contour, u=−i(s−c) sends critical-line zeros to real nodes. For N enclosed zeros counted with multiplicity, the N-by-N power-sum matrix is positive semidefinite exactly when all nodes are real. Interior collisions do not invalidate the test, and no global product formula is needed.",
    "compute": "Verify the residue test on g(u)=(u−1)(u²+1/100): S₀S₂−S₁²=97/50 misses the nonreal pair, but the polynomial u(u−1) gives S₄−2S₃+S₂=−99/5000. For an actual cluster, certify boundary nonvanishing and enclose the required integrals of uʲζ′/ζ; use Hurwitz continuation only if it helps certify the count.",
    "progress_signal": "A strictly negative upper enclosure for a rational quadratic form, together with the Lean contour-to-zero identity, would refute P. A positive semidefinite result settles at most the enclosed cluster."
  },
  {
    "idea": "Build Hardy interpolants from exact even-integer zeta values instead of a fixed cutoff model.",
    "why": "The anchors constrain the actual F, avoiding spurious model zeros. At each fixed right-strip point the interpolation error bound shrinks as anchors are added, although that does not give a nonvanishing margin.",
    "compute": "Use F(0)=1 and F(1/2)=A=π²/12. Verify that the minimum-norm interpolant is I(w)=1+(3/2)(A−1)w/(1−w/2), with ‖I‖²=1+3(A−1)². For U≥‖F‖² prove |F(w)−I(w)|²≤(U−‖I‖²)|w(w−1/2)/(1−w/2)|²/(1−|w|²).",
    "progress_signal": "A certified lower bound on |I| exceeding its error throughout a new region. Proving P would require such regions to exhaust the right strip, not merely pointwise convergence of the interpolants."
  },
  {
    "idea": "Filter folded ξ moments with a rational polynomial that suppresses the first two known line-zero pairs.",
    "why": "Under P, multiplying positive moment weights by p(x)² preserves positivity. Rational approximate heights can therefore define the filter without being mistaken for exact zeros. This test is lower priority than local contour moments because its global Hadamard bridge is still missing.",
    "compute": "For nodes 1,(1+i)/4,(1−i)/4 with m_j=Σx^(j+1), verify that filtering by (1−x)² changes the two-by-two determinant from 13/32 to −25/2048. For ξ, take p(x)=(1−t₁²x)(1−t₂²x) from the rational endpoint centers, enclose folded moments m₀ through m₆, and test the determinant of the filtered moments.",
    "progress_signal": "A strictly negative determinant enclosure for actual ξ would give a concrete target for formalizing the folded moment identity. A positive determinant tests only that filter."
  }
]
