{
  "action": "deepen",
  "reason": "The smallest observed relative margins occur near the diagonal with growing deficit. The infinite certificate stops at h = 48, and the earlier scaling test stopped at h = 32. An exact first-row formula can test this regime at indices in the thousands without computing entire permutation rows.",
  "hypothesis": {
    "idea": "Test whether the full coefficient changes sign for h ≥ 49 as m moves from the stability boundary 2h+1 to order h², with n−m small.",
    "why": "The positive trend previously observed at m = h²/2 samples only one scaling. Varying both h and m tests whether that trend persists between the linear and quadratic regimes.",
    "compute": "Write W_t(s) = [x^(s−t)]P_s. For s ≥ 2t, the Bernstein creation formula and the Young-lattice identity DU−UD=1 give W_t(s) = Σ_{i,j=0}^t (−1)^(i+j) binom(s,t−i) binom(s,t−j) G_t(i,j), where G_t(i,j) = Σ_ℓ binom(t−i,ℓ) binom(t−j,ℓ) ℓ! over max(0,t−i−j) ≤ ℓ ≤ min(t−i,t−j). Cross-check against existing exact rows first. For every h = 49,…,128, take m in {2h+1,3h,4h,8h,floor(h²/4),floor(h²/2),h²} and n−m in {0,1,2,7}, retaining n ≥ 193. Compute the full integer convolution difference at d = m+n−h. Report both product coefficients for any negative result; otherwise report the smallest exact relative margin and its parameters."
  }
}
