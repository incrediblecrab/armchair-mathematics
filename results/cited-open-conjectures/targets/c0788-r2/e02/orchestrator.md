{
  "action": "deepen",
  "reason": "At n=9 the previous searches excluded large structured families but left asymmetric 17-sets largely untested. Fixing 14 points makes it cheap to test every three-point completion of a seed, without imposing any symmetry on the missing points.",
  "hypothesis": {
    "idea": "An asymmetric 14-point seed B in C₉² with no nine-point zero sum may admit three jointly compatible extensions, giving a counterexample at the odd threshold 17.",
    "why": "Write Σⱼ(B) for sums of j distinct seed points. Retain each x outside B with −x∉Σ₈(B), and join x,y when −(x+y)∉Σ₇(B). A triangle x,y,z completes B exactly when −(x+y+z)∉Σ₆(B): the four tests exhaust witnesses using zero, one, two, or three new points.",
    "compute": "Generate distinct seeds by random greedy growth from the empty set and by deleting and regrowing points from unsuccessful near-threshold sets. Compute the restricted sumsets by bitset DP and test every triangle for each seed. If one passes, output the 17 coordinates and independently count all nine-point zero sums by direct enumeration of the 24,310 nine-subsets. If none passes, report the number of distinct seeds exhausted, not a global exclusion."
  }
}
