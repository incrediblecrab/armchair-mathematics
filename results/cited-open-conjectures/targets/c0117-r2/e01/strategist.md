[
  {
    "idea": "Test the diagonal m=n at degrees d=2k with n/3 ≤ k ≤ 2n/3, where the equal-width split can contribute negatively.",
    "why": "At n=3, k=2, the split (2,2) contributes 1·13−4²=−3, yet the full coefficient is 22−18=4. This gives a concrete failure mechanism to test: at a larger n, the other splits might no longer compensate.",
    "compute": "For 18 ≤ n ≤ 49, build exact rows through size 50 by Robinson–Schensted: sum (f^λ)² over shapes with first row k, computing f^λ by corner removal from f^∅=1. For each target degree, compute both full convolutions A=[x^(2k)]P_(n−1)P_(n+1) and B=[x^(2k)]P_n².",
    "progress_signal": "When the equal split is negative, rank cases by the contribution from all other splits divided by its absolute value. A ratio below 1 gives a certificate (n,n,2k,A,B) with A<B; a negative split alone does not."
  },
  {
    "idea": "Search a fixed distance r below the highest degree, on the infinite families m=t, n=t+g, d=2t+g−r.",
    "why": "At the highest degree the two products tie exactly. Just below it, counting requires only shapes with a small number of boxes outside the first row. This makes it possible to test arbitrarily large t without extrapolating numerical trends.",
    "compute": "Take 2 ≤ r ≤ 16 and g in {0,1,4,16}. Compute b_j(s)=P_(s,s−j) by summing squared hook-length dimensions over valid shapes (s−j,μ), with μ a partition of j. Convolve these rows at total defect r and subtract in the paper's order. For t ≥ 2r+1 the result is a polynomial in t of degree at most 2r: each fixed-tail dimension is polynomial of degree j. Interpolate from 2r+1 consecutive exact values and isolate its real roots. Check 2 ≤ t ≤ 2r directly.",
    "progress_signal": "A negative interval counts only if it contains an admissible integer t; at that t, report the two exact hook-sum convolutions. If no such integer exists, the entire tested ray is excluded, not just its sampled prefix."
  },
  {
    "idea": "Test genuinely off-diagonal pairs on the upper shoulder of the typical total LIS: m=t², n=m+g, with 5 ≤ t ≤ 12 and g in {1,t,2t}.",
    "why": "Moving one element from the smaller size to the larger lowers the heuristic center 2√m+2√n. On the upper shoulder this could reduce the probability of a given total LIS enough to outweigh the exact factorial advantage (n+1)/m of the left product. Neither effect alone decides the sign.",
    "compute": "Scan d=2t+floor(2√n)+h for −8 ≤ h ≤ 6. Only sizes through 169 and widths through 55 are needed. For a fast exact table, write F_k(z)=Σ_s u_k(s)z^s/(s!)². Use the Toda identity for Gessel's determinants, F_(k+1)F_(k−1)=F_k(F'_k+zF''_k)−z(F'_k)², starting with F_0=1 and F_1=Σ_s z^s/(s!)² through degree 225. Difference adjacent width counts to recover P_(s,k), then convolve.",
    "progress_signal": "Record the smallest exact ratio A/B, where A=[x^d]P_(m−1)P_(n+1) and B=[x^d]P_mP_n. A ratio below 1 yields the certificate (m,n,d,A,B); otherwise the scan is evidence for the conjecture in this shoulder band."
  }
]
