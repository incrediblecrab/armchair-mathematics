[
  {
    "idea": "Detect simple critical-line zeros exactly by a second difference of analytic orders. Put F(z)=ζ(1/2+iz), define g♯(z)=conj(g(conj z)), and set A_k=Σ_{j=0}^k F⁽ʲ⁾(F⁽ʲ⁾)♯ for k=0,1,2.",
    "why": "At a real zero of F of order m, A_k has order 2·max(m−k,0): on the real axis its summands are squared norms, so leading terms cannot cancel. Thus ord A₀−2 ord A₁+ord A₂ is exactly 2 at a simple zero and 0 everywhere else on the real axis. This needs neither a Hardy phase nor a bound on off-line zeros.",
    "compute": "First prove the order identity in Lean for a germ F(z)=(z−r)^m g(z), g(r)≠0. Independently prove the scalar integral ∫_ℝ log(1+h²/x²) dx=2πh for h>0. These are the local inputs for extracting the count from L=log|A₀|−2log|A₁|+log|A₂|.",
    "progress_signal": "The first milestone is the exact selector for every m, including triple zeros. The next is a finite-window identity: for nonzero endpoints, the integral of L(t+ih)+L(t−ih)−2L(t) over the window, divided by 4πh, tends to its simple critical-line count. A positive κ would still require a lower estimate for this statistic."
  },
  {
    "idea": "Use a time weight with compact Fourier support to make short Dirichlet-polynomial moments exactly diagonal, rather than estimating each off-diagonal term by integration by parts.",
    "why": "For n≤X the frequencies log n are separated by more than 1/X. The weight K(t)=(sin(t/(2X))/(t/(2X)))² has angular Fourier support [−1/X,1/X]. Thus every translate of K annihilates all cross terms, including for coefficients carrying derivative or mollifier weights.",
    "compute": "Start in Lean on the frequency side: prove that the intervals [log n,log n+1/X] have disjoint interiors, and compute the squared L² norm of their weighted indicator sum. Plancherel then gives ∫K(t−u)|Σ aₙ n^(−it)|² dt=(∫K)Σ|aₙ|² for every u.",
    "progress_signal": "The exact finite-polynomial identity is independently checkable. For X=o(T), averaging its translates over [T−H,2T+H] with H=√(TX) should give an upper bound (T+O(√(TX)))Σ|aₙ|² on [T,2T]. Apply this only to a genuinely truncated polynomial; the time-dependent dual factor and truncation tails remain separate obligations."
  },
  {
    "idea": "Attack the denominator through horizontal argument variation: count real-part crossings of the alternating eta function, not zeta zeros in growing disks.",
    "why": "Pairing consecutive eta terms gives |η(s)|≤|s|/Re(s) for Re(s)>0 by integrating |s|x^(−Re(s)−1) over disjoint intervals [2n−1,2n]. Meanwhile Re η(2+it)≥1/4 by the absolutely convergent tail. These give both sides of a fixed-radius Jensen estimate with explicit constants.",
    "compute": "Use G_t(z)=(η(z+it)+η(z−it))/2, which equals Re η(z+it) for real z. On |z−2|≤7/4 prove |G_t(z)|≤4(|t|+4). Jensen at inner radius 3/2 then bounds the number B of real-part crossings on [1/2,2] by B·log(7/6)≤log(16(|t|+4)).",
    "progress_signal": "Prove the crossing bound first. At heights avoiding zero ordinates with cos(t log 2)<0, the factor 1−2^(1−s) stays in the right half-plane, so the bound transfers to an O(log t) horizontal argument increment for ζ. This isolates a denominator milestone; the rectangle argument and gamma main term are still needed."
  }
]
