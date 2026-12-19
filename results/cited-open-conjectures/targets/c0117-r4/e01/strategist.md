[
  {
    "idea": "Test even degrees t=2k near the diagonal, where the equal-width split (k,k) can contribute negatively.",
    "why": "The paper's rows give a concrete seed: at m=n=5 and t=6, the (3,3) contribution is 9·381−61²=−292, although the full coefficient is +903. A failure would occur if the other splits stopped compensating. For fixed k and nearly equal large sizes, the (k,k) split has the largest exponential growth among splits of 2k.",
    "compute": "Scan 18≤n≤160, n−8≤m≤n, and 3≤k≤12. Only LIS widths through 23 are needed. Compute Gessel's series B_j(y)=Σ_s u_j(s)y^s/(s!)² using the Toeplitz minor identity B_{j+1}B_{j−1}=B_j(B_j′+yB_j″)−y(B_j′)², starting with B_0=1 and B_1=Σ_s y^s/(s!)² through degree 184. Difference adjacent caps to get exact P_{s,i}, then sum every split of 2k in both products.",
    "progress_signal": "For each negative equal-split contribution, record its magnitude and the signed sum of the remaining splits. Only a negative full sum, reported with (m,n,2k) and the two integer product coefficients, is a counterexample."
  },
  {
    "idea": "Test genuinely off-diagonal pairs on the upper shoulder of the total LIS distribution, just above the mode of P_m P_n.",
    "why": "Moving one element from the shorter permutation to the longer one increases the total number of pairs by a factor (n+1)/m. But the typical LIS scale 2√s is concave, suggesting that the typical sum of the two LIS lengths moves left. Just above the mode, a loss of probability could outweigh the factorial gain. A diagonal-only search would not test this imbalance.",
    "compute": "Build all rows through size 48 by the Young-lattice recurrence f(λ)=Σ f(λ minus one removable corner), starting at f(empty)=1. RSK gives P_{s,i}=Σ f(λ)² over shapes of size s with first row i. For 18≤n≤47 and ceil(n/2)≤m<n, find the largest modal degree t₀ of P_m P_n. Compare both exact product coefficients at t₀ through min(t₀+8,m+n−1).",
    "progress_signal": "Rank cases by the exact ratio [x^t](P_{m−1}P_{n+1})/[x^t](P_m P_n). Report the minimizing (m,n,t), its distance above the mode, and both integers. A ratio below one certifies failure; a minimum at least one clears this window."
  },
  {
    "idea": "Test fixed deficits d below the top degree when the shorter permutation is at a Young-diagram shape cutoff. This family can be checked for every longer size n, not just up to a numerical ceiling.",
    "why": "At deficit j, the shape is (s−j,μ) with μ a partition of j. Shrinking s by one removes shapes with μ₁=s−j from the positive product's shorter factor. This is a discrete source of loss. On the longer side, once s≥2j all tails fit and the hook-length formula makes A_s(j)=P_{s,s−j} a polynomial in s of degree at most 2j.",
    "compute": "Take 2≤d≤16 and d≤m≤2d+1. Enumerate the tails by hook lengths and form F(n)=Σ_{j=0}^d (A_{m−1}(j)A_{n+1}(d−j)−A_m(j)A_n(d−j)), treating impossible shapes as zero. Check m≤n<N=max(m,2d) directly. For n≥N, interpolate F from 2d+1 consecutive exact values: the degree bound is 2d. Isolate its real roots exactly and test an integer in each constant-sign interval that contains an integer n≥N.",
    "progress_signal": "Any F(n)<0 gives the explicit certificate (m,n,t=m+n−d,F(n)). If none is negative, the polynomial sign checks rule out this entire cutoff family for all n≥m, rather than merely suggesting eventual positivity."
  }
]
