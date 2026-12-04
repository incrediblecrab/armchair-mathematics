{
  "action": "deepen",
  "direction": "P",
  "reason": "Neither direction is settled. Test whether the ternary-grid estimate can be removed from the two-grid criterion, leaving one signed arithmetic bound for P.",
  "hypothesis": {
    "idea": "Set h = 2πi/log 2. For each fixed s with 1/2 < Re(s) < 1, prove that the average of ζ(s+kh) for 0 ≤ k < K tends to 1/(1−2^(−s)), which is nonzero.",
    "why": "If the second difference of 1/ζ with step h extends holomorphically to the strip, each negative Laurent coefficient along s+kh is affine in k. A pole at s would make one such coefficient nonzero at all but at most one index, forcing ζ(s+kh) to vanish eventually. The nonzero average rules this out.",
    "compute": "Truncate Euler–Maclaurin at X=K². Powers of two give the limiting geometric sum exactly as X tends to infinity. For other n, bound the geometric average by O(1/(K·dist(log₂ n,ℤ))) and sum by distance to the nearest dyadic endpoint. Target total error O_s(K^(1−2Re(s)) log(2K)). Formalize this sampling lemma and the pole contradiction, then connect them to the dyadic affine-fit bound E₂(X) ≪ε X^(4+ε); that bound remains unproved."
  }
}
