{
  "action": "deepen",
  "reason": "No row with n≤128 can fail at any order. For 129≤n≤400, the shoulder search left both the tails and orders above four open. Testing complete rows can close both gaps.",
  "hypothesis": {
    "idea": "A first negative entry may occur outside the tested shoulder or after order four, before the row reaches the factor-3 bound.",
    "why": "The first order meeting the row-wide bound rose from 0 to 5 as n increased. Positivity through order four is therefore not a sufficient stopping rule.",
    "compute": "For n=129 through 400 in increasing order, reconstruct every P_{n,k} by differencing exact Gessel cumulative counts. Iterate each zero-padded row until an entry is negative or every index satisfies a_k²≥3a_{k−1}a_{k+1}. If a negative occurs at (n,k,r), independently recompute the original counts on [k−r,k+r], then report the exact preceding triple (u,v,w) and v²−uw<0. Otherwise record the first certifying order for each n."
  }
}
