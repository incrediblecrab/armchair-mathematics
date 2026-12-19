[
  {
    "idea": "Look for a delayed failure at depths 5–12 in the complete rows n = 51, 55, and 60.",
    "why": "For a strictly log-concave row, put r_k = a_{k-1}a_{k+1}/a_k². After one pass, r'_k = r_k²(1-r_{k-1})(1-r_{k+1})/(1-r_k)². An isolated r_k close to 1 can therefore cross 1 even after several positive passes.",
    "compute": "Build each row by RSK: sum (n!/∏ hook lengths of λ)² over partitions λ of n with first part k. Apply L with exterior zeros, checking every pass through depth 12. Stop early if a nonnegative iterate satisfies a_k² ≥ 3a_{k-1}a_{k+1} everywhere: this inequality is preserved by L.",
    "progress_signal": "For a failure, report (n, depth, k), the exact preceding triple (u,v,w), and v²−uw < 0. Reaching the factor-3 bound instead rules out that entire row at every later depth; merely surviving depth 12 does not."
  },
  {
    "idea": "Test for a shallow failure on the shoulders of the LIS peak, comparing integer and half-integer placements of 2√n.",
    "why": "On the Tracy–Widom scale, L on a smooth profile f with mesh h has leading term h²((f')²−ff''). Even if f is log-concave, this new profile need not be. Pairing n = m² with n = m² + ⌊m/2⌋ shifts the sampling grid by roughly half a site.",
    "compute": "For m = 10, 14, 18, test both n values, all |k−2m| ≤ 3⌈m^(1/3)⌉, and depths 1–6. Compute exact Gessel series using F_0=1, F_1=Σ t^q/(q!)² and the Toda recurrence F_{b+1}F_{b-1}=F_b(tF'_b)'−t(F'_b)². Store factorial-scaled coefficients; start at degree max(n)+K, where K is the largest tested k plus 6, since each step loses one degree. Extract P_{n,b}=(n!)²[t^n](F_b−F_{b-1}).",
    "progress_signal": "Save the 2j+1 exact original coefficients around any negative depth-j entry and recompute its apex by shrinking the window once per pass. This certifies the sign without treating a window edge as zero or relying on the limiting density."
  },
  {
    "idea": "Search the far right tail as polynomial families in n, with fixed defect d = n−k between 4 and 12.",
    "why": "Every contributing shape is (n−d,μ) with μ a partition of d. For n ≥ 2d the hook formula makes the exact coefficient a polynomial in n, so one computation can detect a failure beyond any enumerated row size.",
    "compute": "Pad μ with zeros to length d and let f^μ be its hook-length tableau count. Form A_d(n)=Σ_{μ⊢d}[(f^μ/d!)∏_{i=1}^d(n−d−μ_i+i)]², with A_0=1. For 4 ≤ d ≤ 12 and 1 ≤ j ≤ 4, form Q(n)=(L^j A)_d in defect order. Start at N=2(d+j), where the whole input window is valid. Test integers from N through 512; at 513 compute all forward differences of Q through its degree.",
    "progress_signal": "A negative Q(n) gives the explicit witness (n,k=n−d,depth=j) and its exact value. If the finite scan is nonnegative and all forward differences at 513 are nonnegative, Newton's expansion excludes every n ≥ N for that defect and depth."
  }
]
