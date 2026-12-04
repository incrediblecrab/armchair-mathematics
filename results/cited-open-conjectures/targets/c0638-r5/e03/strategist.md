[
  {
    "idea": "Test the first Charlier sign change on the left of the typical LIS length. For each n from 193 through 320, find the first j with C_j(n) ≤ 0 and test k = n−j and n−j+1.",
    "why": "The right-tail searches used a region where the Charlier ratios stay positive. At the first sign change, A_r = C_r(n)²/r! can have a trough. The convolution for U_r has no A_{r−1} term because d₁ = 0. The question is whether a trough survives after removing the non-first-row contributions to U_r.",
    "compute": "Locate j by the integer recurrence (3.14). For each candidate, compute S_w = (n!)²[zⁿ]F_w for w = k−2 through k+1 by modular radial Toda with CRT modulus greater than n!. Difference adjacent S_w to obtain the three exact permutation counts.",
    "progress_signal": "Compare the sign of U_r²−U_{r−1}U_{r+1} with the sign of the actual gap D at r = n−k. A negative U gap followed by positive D shows exactly where the proposed mechanism fails; only D < 0 certifies a counterexample."
  },
  {
    "idea": "Look for a left-side width where tableau weight is spread over unusually many shapes. Test n = 67, 70, 73, 76 and 3√n/4 ≤ k ≤ 3√n/2.",
    "why": "Let I_k be the sum of f^λ over shapes of width k. Then H_k = P_{n,k}/I_k² is the probability that two independent uniform tableaux of that width have the same shape. A dip in H_k can undo log-concavity of I_k: many competing shapes at the center need not produce many matching pairs.",
    "compute": "Enumerate partitions only through the largest required neighbor width. In one hook-length pass accumulate I_j = Σf^λ and P_{n,j} = Σ(f^λ)². Rank centers by H_k²/(H_{k−1}H_{k+1}) using integer cross-products.",
    "progress_signal": "There is an exact threshold: the collision ratio must fall below (I_{k−1}I_{k+1}/I_k²)², not merely below 1. At any crossing, report n, k, the three permutation counts, and their negative gap."
  },
  {
    "idea": "Test the right tail where conditioning on size n removes a preference for sizes two standard deviations larger. Use n = 211, 257, 307 and floor(2√n)+9 ≤ k < √(10n).",
    "why": "For Poisson mean n, put m = n+ceil(2√n). The exact ratio L_k = nP_{m+1,k}/((m+1)²P_{m,k}) says which of sizes m and m+1 is more likely given LIS k. A crossing of 1 locates a change in size preference without using a floor jump or assuming that a near-tie is a curvature failure.",
    "compute": "Scan the band, prioritizing widths bracketing L_k = 1. Reconstruct the fixed-size counts through M = 2n by modular Toda and CRT with modulus greater than M!. To measure the conditioning effect, sum G_j = Σ n^a P_{a,j}/(a!)² through a = M. Bound its omitted positive tail by n^(M+1)/((M+1)! (1−n/(M+2))) using P_{a,j} ≤ a!.",
    "progress_signal": "Compare the exact fixed-size ratio with the rational enclosure for the Poissonized ratio G_k²/(G_{k−1}G_{k+1}). A smaller fixed-size ratio establishes curvature loss from conditioning; only a ratio below 1 disproves Chen. The existing positive gaps favor the conjecture."
  }
]
