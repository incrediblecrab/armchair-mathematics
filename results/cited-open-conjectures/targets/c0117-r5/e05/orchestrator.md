{
  "action": "deepen",
  "reason": "The exact rows already computed through 193 can test an infinite region: every pair of indices in the top 49 degrees. This targets the upper edge, where the observed positive margins are smallest, without repeating the finite scan.",
  "hypothesis": {
    "idea": "For each deficit 2 ≤ h ≤ 48, the difference D = [x^(m+n−h)](P_(m−1)P_(n+1) − P_mP_n) has a nonnegative Newton expansion after removing the factor n−m+1 in the stable region.",
    "why": "For m ≥ 2h+1, the hook-length formula makes D a polynomial of total degree at most 2h−1. It vanishes identically at n=m−1 by product symmetry, so Q=D/(n−m+1) has degree at most 2h−2. Nonnegative Newton coefficients in u=m−(2h+1) and v=n−m would prove D≥0 for every u,v≥0.",
    "compute": "For each h, evaluate Q exactly on u,v≥0 with u+v≤2h−2 and test every mixed forward difference at (0,0). For each remaining 3≤m≤2h, test the univariate forward differences of D at n=2h through order 2h−1; smaller n are covered by the exhaustive scan. Both tests need rows only through P_(4h). If a Newton coefficient is negative, use it to guide evaluation beyond the grid; report a counterexample only for an explicit (m,n,d) with an exact negative full convolution."
  }
}
