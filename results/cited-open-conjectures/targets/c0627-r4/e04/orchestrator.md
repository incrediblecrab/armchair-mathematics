{
  "action": "deepen",
  "reason": "A reduction modulo 3 can test all nine-point supports at (q,r,k)=(9,4,4), not just binary vertices. It yields certificates valid for every lift to C₉⁴.",
  "hypothesis": {
    "idea": "Every nine-point support at length 68 admits either a 9-term zero sum or a 36-term zero sum using each point in multiples of three.",
    "why": "A candidate has multiplicities mᵢ=8−dᵢ with Σdᵢ=4, since nine copies of any point already give a 9-term zero sum. Thus every point supplies at least one triple and all but at most one supply two. Writing aᵢ=gᵢ mod 3, selecting 3cᵢ copies sums to zero modulo 9 exactly when Σcᵢaᵢ=0 modulo 3. Equal residues give a 9-term zero sum using one triple from one point and two from the other; three distinct collinear residues give one using a triple from each. By the established 9-to-36 deduction, only nine distinct residues with no collinear triple remain.",
    "compute": "Enumerate nine-point caps in F₃⁴ by affine dimension, fixing an affine frame in each dimension. For each cap and each possible singleton label j, test by exact subset DP for Σcᵢ=12 and Σcᵢaᵢ=0, with cⱼ≤1 and all other cᵢ≤2. Success for every case rules out the entire nine-point family. If a case misses, retain that cap and label for a lift search with the actual multiplicities; report a counterexample only for explicit lifted points with exact indexed count A₆₈(36,0)=0."
  }
}
