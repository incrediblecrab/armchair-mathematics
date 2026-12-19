{
  "action": "deepen",
  "reason": "Order 27 is the smallest size not ruled out. Every tree of this order has a unique centroid, so one enumeration covers all 751,065,460 isomorphism classes.",
  "hypothesis": {
    "idea": "Test whether two nonisomorphic 27-vertex trees have the same stable principal specialization.",
    "why": "Removing the centroid gives an unordered multiset of rooted limbs of total order 26, each of order at most 13. Conversely, every such multiset determines one tree up to isomorphism, so distinct canonical multisets certify nonisomorphism.",
    "compute": "Enumerate the multisets and verify the class count. Check that D_27 is nonzero modulo 998244353 at q=3 and q=9, then use the rooted recurrence to group trees by the pair of residues (S_T(3), S_T(9)), retaining recoverable enumeration IDs. For every tied pair, compare exact stable coefficients starting at weight 0. A first difference excludes the pair; agreement through weight 351 inclusive certifies equality because deg(D_27 S_T) ≤ 351 and D_27(0)=1. For a certified collision, report both canonical limb multisets and the common exact numerator D_27 S_T."
  }
}
