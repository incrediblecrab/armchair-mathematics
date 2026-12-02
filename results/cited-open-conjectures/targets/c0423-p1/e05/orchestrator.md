{
  "action": "extremes",
  "reason": "The least-tested branch is n ≡ 1 (mod 3). Here every three-square representation has a unique coordinate not divisible by 3, and that coordinate alone distinguishes good representations from bad ones. This gives an exact search rather than a test of selected rotations.",
  "hypothesis": {
    "idea": "Every remaining n > 1 in this branch has a witness with a small nonnegative coordinate a not divisible by 3. Search for exceptions and measure the largest least such a.",
    "why": "Put t = 20n+2. Since t ≡ 1 (mod 3), exactly two coordinates are divisible by 3, so t = a²+9(b²+c²). Since t ≡ 2 (mod 5), the three squares modulo 5 are either (0,1,1) or (4,4,4), up to permutation. Thus n is represented if and only if some 0 ≤ a ≤ √t satisfies a² ≡ t (mod 9), a ≡ 0,±1 (mod 5), and (t−a²)/9 is a sum of two squares.",
    "compute": "Precompute exact two-square membership and scan the six admissible classes of a modulo 45 in increasing order for every remaining candidate through n = 100,000,000. Use n = 1 as a negative control. If all candidates pass, report the largest least a and an explicit witness attaining it. For any miss, exhaust the admissible a and certify each positive quotient (t−a²)/9 by a prime q ≡ 3 (mod 4) of odd valuation."
  }
}
