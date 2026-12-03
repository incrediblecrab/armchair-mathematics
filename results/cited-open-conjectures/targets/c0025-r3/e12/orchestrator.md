{
  "action": "deepen",
  "reason": "Test both line actions of PSUₙ(2) in one calculation. The determinant correction contributes only when 3 divides n, so values at prime dimensions do not settle the priority cases n=6 and 9.",
  "hypothesis": {
    "idea": "Both the nonsingular-line and isotropic-line actions satisfy the bound for every n≥4. Compute their exact proportions without enumerating the full group.",
    "why": "For each of the three scalar eigenvalues, let λ be its Jordan partition. A nonsingular eigenline exists iff λ has a part of size one. An isotropic eigenline exists iff λ has a part larger than one or at least two parts of size one. Thus each derangement condition restricts only three local factors of the unitary cycle index.",
    "compute": "Let A(t)=Σλ w(λ)t^|λ|, with w(λ) the reciprocal unitary centralizer order for the scalar primary type. For nonsingular lines restrict this sum to partitions with no part one to get B(t); for isotropic lines take B(t)=1+t/3. Set R=B/A and let ω be a primitive cube root of unity. For each action compute δ exactly as [tⁿ]{R(t)³/(1−t)+2R(t)R(ωt)R(ω²t)}. This filters for determinant one: the unrestricted cycle-index series is 1/(1−t) for the trivial determinant character and 1 for either nontrivial character. Start at n=4, cross-check the nonsingular result 5593/12672 at n=5, and compare exact coefficients with 89/325. If the limit R(1)³ is above threshold, bound coefficients of the remainder after subtracting R(1)³/(1−t) on a circle 1<|t|<2 to reduce all remaining ranks to a finite check."
  }
}
