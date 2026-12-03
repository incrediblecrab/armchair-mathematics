{
  "action": "deepen",
  "reason": "One batch of width certificates can settle every degree through 12 and close all five outstanding tails for m=22,23 without computing permutation rows at six-digit indices. The key is that m≤21 is already settled, so almost no small-index exceptions remain.",
  "hypothesis": {
    "idea": "For each k=6,…,11, the column w_s=A(s,k) is log-convex from s=2k onward. Test this threshold rather than assuming it.",
    "why": "For degree d, only widths k≤d−1 occur. If all those columns are log-convex on [m−1,n+1], endpoint interpolation followed by weighted AM–GM on complementary widths gives D≥0. For d≤12 and m≥23, m−1≥22 suffices under the proposed thresholds. At m=22 the only outstanding degrees are 7 and 8, which need widths only through 7.",
    "compute": "For each width, use exact Gessel moments and find an anchor N with H_N>X_N and H_{N+1}>k²(k−1)²H_N, using the log’s notation. Check H(w)_s≥0 directly for 2k≤s<N. Record the anchor and the last negative index, if any; use the actual certified thresholds if 2k fails. Apply interpolation wherever it qualifies and intersect any exceptions with the known residual intervals. A negative column minor alone is not a counterexample: report one only if the full convolution gives an exact D<0."
  }
}
