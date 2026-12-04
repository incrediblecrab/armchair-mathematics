[
  {
    "idea": "Test the first two-row correction: n = 2k+2+d with 25 ≤ k ≤ 64, −2 ≤ d ≤ 8, and n > 50.",
    "why": "At d=0, the Charlier count U_{n-k}(n) first overcounts P_{n,k}, by exactly Catalan(k+1)² from the rectangle (k+1,k+1). The corrections for k−1 and k+1 start at d=−2 and d=2. This gives a specific place where the middle count can lose log-concavity even if the uncorrected counts retain it.",
    "compute": "For h=k−1,k,k+1, evaluate U_{n-h}(n) by the paper’s finite coefficient formula. Set e=n−2h−2. If e≥0, subtract the squared hook-length dimensions of (h+1+a,h+1,μ) over a≥0 and partitions μ with a+|μ|=e. By (3.15) this gives exactly P_{n,h}: no third-row correction is possible since n<3h+6.",
    "progress_signal": "Compare the integer gap before and after subtraction. If the corrected gap is negative, report n, k, all three corrected counts, and their signed gap."
  },
  {
    "idea": "Search the right shoulder for a lattice-alignment effect: for 51 ≤ n ≤ 384, test k=floor(2√n)+j with 1 ≤ j ≤ 8.",
    "why": "Here the limiting density predicts positive curvature, but the lattice second difference is only of order n^(−1/3). Log-concavity after Poissonization does not settle its sign at fixed n. Scanning consecutive sizes tests both integer and half-integer alignments of 2√n.",
    "compute": "Use radial Toda (2.47) as a formal-series recurrence: F_{h+1}=[F_h(F_h′+zF_h″)−z(F_h′)²]/F_{h−1}, starting with F_0=1 and F_1=Σ z^i/(i!)² through degree 440. Each step loses one degree; only F_48 is needed. Compute (n!)²[z^n](F_h−F_{h−1}) modulo primes greater than 440 whose product exceeds 384!, then reconstruct the counts before comparing products.",
    "progress_signal": "Track the smallest exact ratio P_{n,k}²/(P_{n,k−1}P_{n,k+1}) and its lattice alignment. A ratio strictly below one gives a certificate from the reconstructed triple; equality does not."
  },
  {
    "idea": "Test whether mixing tableau heights creates a dip on the left shoulder: n=51,54,57,60,63,66 and floor(√n) ≤ k ≤ floor(2√n)−3.",
    "why": "A shape of width k must have height at least ceil(n/k). As k changes, different heights can supply the two neighboring counts. Even log-concave height slices need not have a log-concave sum.",
    "compute": "Enumerate partitions at each listed size. Accumulate (f^λ)² by width j and height h into W[j,h] using the hook-length formula. Set P_j=Σ_h W[j,h] and check Σ_j P_j=n!. Compute the full gap D=P_k²−P_{k−1}P_{k+1} and the within-height contribution B=Σ_h(W[k,h]²−W[k−1,h]W[k+1,h]).",
    "progress_signal": "D−B measures the cross-height contribution exactly. B≥0 but D<0 would isolate mixing as the cause and the three full counts would certify failure. A negative cross-height contribution alone is not a counterexample; the cited evidence favors the conjecture."
  }
]
