[
  {
    "idea": "Test whether a negative equal-width split can dominate at degree d = 2k with k near 2m/3.",
    "why": "Counting permutations with a marked increasing k-subsequence gives the proxy binom(s,k)^2 (s−k)!. Its growth ratio s²/(s−k) decreases near s = 3k/2. If the exact LIS counts share that decrease, the equal split contributes negatively. Here the total defect grows with m, unlike the fixed-defect rays.",
    "compute": "Write A(s,k) = P_{s,k}. Take m = 48, 51, 54, 57, 60; n = m+1 or m+2; and k = 2m/3−1, 2m/3, 2m/3+1. Compute both the equal-split difference T = A(m−1,k)A(n+1,k) − A(m,k)A(n,k) and the full D(m,n;2k). Only defects i ≤ 44 are needed: sum squared hook-length dimensions over shapes (s−i,μ) with μ a partition of i and μ₁ ≤ s−i.",
    "progress_signal": "Compare −T with the contribution D−T from all other splits. A negative T identifies the proposed mechanism; only −T > D−T certifies a counterexample. Record the triple and both integer product coefficients."
  },
  {
    "idea": "Target nearby indices where just one factor changes its modal LIS width.",
    "why": "If the least mode moves from m−1 to m but stays put from n to n+1, the two products' peak summands occur at different degrees. Near the diagonal, the left product's factorial advantage is only (n+1)/m. The question is whether the local loss of probability mass exceeds that advantage.",
    "compute": "Let b_s be the least mode of P_s. For 48 ≤ m < n ≤ 128 with n−m ≤ 4, select b_m = b_{m−1}+1 and b_{n+1} = b_n, or the reverse pattern. Test d = b_m+b_n+j for −3 ≤ j ≤ 3. Exact rows through 129 can be batched using Gessel's determinants in t = x²: start T₀ = 1, T₁ = Σ t^i/(i!)² through degree 258 and use T_{k+1}T_{k−1} = T_k(T′_k+tT″_k)−t(T′_k)². Reconstruct (s!)²[t^s](T_k−T_{k−1}) using primes above 258 with product greater than 129!.",
    "progress_signal": "Set H_s = P_s/s!. The exact coefficient ratio [x^d](H_{m−1}H_{n+1}) / [x^d](H_mH_n) must fall below m/(n+1), not merely below 1. Rank candidates by this threshold gap and report the two unnormalized integers for any crossing."
  },
  {
    "idea": "Test a highly unequal pair at the degree where the short factor's two highest widths exchange dominance.",
    "why": "At d = m+t, the right product's top two short-width contributions are a = A(n,t) and b = (m−1)²A(n,t+1). On the left, width m disappears. Appending a maximum covers a, but does not by itself cover b. Taking n near (m−1)² puts their crossover at a macroscopic long width rather than at fixed degree or fixed defect.",
    "compute": "Take 8 ≤ m ≤ 11 and n = (m−1)²+e for −2 ≤ e ≤ 2. Over 11n/20 ≤ t ≤ 3n/4, find the integer t minimizing |a−b|/(a+b) by exact cross-multiplication. Test that t and its in-range neighbors. Use the paper's short rows and hook-length sums for the long rows; neither product needs a long-factor defect exceeding 45.",
    "progress_signal": "Compare a+b with its left counterpart A(n+1,t+1)+(m−2)²A(n+1,t+2), then include every remaining split. Only a negative full D(m,n;m+t) is a certificate. Without one, the evidence still favors the conjecture."
  }
]
