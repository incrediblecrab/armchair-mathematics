{
  "action": "extremes",
  "reason": "The tight cases are the lengths just before the benchmark gains its kth square. Searching for a shorter span of k squares tests every offset for a given step without guessing a or sampling N.",
  "hypothesis": {
    "idea": "A square residue class with an unusually dense run of roots may fit k squares into fewer terms than the class 1 modulo 24.",
    "why": "Let u_k be the kth positive integer coprime to 6. The benchmark first reaches k squares at B_k = 1 + (u_k²−1)/24. For a positive step q, consecutive nonnegative roots x₁ < ⋯ < x_k of one square residue class give k squares in exactly L = 1 + (x_k²−x₁²)/q terms starting at a = x₁². A counterexample exists for this run precisely when max(6,L) < B_k.",
    "compute": "First test 1 ≤ q ≤ 10000 and 5 ≤ k ≤ 100. Group roots in [0,q−1] by x² mod q, sort each group, and extend periodically by adding q. Test every starting root in the first period: shifting a later run back by q preserves the residue and decreases its span. For any hit, set N = max(6,L), list the square indices, and recount both progressions exactly, noting whether zero matters. If the bounded scan is clean, extend to larger q with many distinct small prime factors, where unit square classes have many roots."
  }
}
