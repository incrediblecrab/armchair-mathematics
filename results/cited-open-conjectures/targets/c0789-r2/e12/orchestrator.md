{
  "action": "team",
  "reason": "At s=10, the log excludes the Gewirtz support and order-11 symmetry, not the parameter. Check the possible unrestricted theorem while independently testing order-3 and order-5 symmetry. Neither search needs a biplane catalogue or assumes that the original signing preserves the symmetry.",
  "hypothesis": {
    "idea": "A signable (56,11,2) biplane may admit an automorphism of order 3 or 5. Both cases reduce to explicit orbit searches on K₁₁.",
    "why": "For p=3 or 5, summing the p translates of a signing over F₂ gives an invariant signing. Since p does not divide 56, some support row is fixed; normalize there. If the induced permutation on K₁₁ fixes f vertices, it fixes (f−1)(f−2) oriented factors by counting fixed rows and columns. At a moved vertex their images must be distinct: one agreement propagates around its p-cycle. Thus (f−1)(f−2)≤10−f, leaving only cycle types 3³1² and 5²1. Neither fixes a factor.",
    "compute": "First, locate Theorem 2.8 and check its actual hypotheses against an arbitrary s=10 incidence matrix, especially any symmetry assumption. In parallel, run one search per cycle type: enumerate permutations of 11 vertices without 1- or 2-cycles modulo reversal, form generator orbits, and discard internally incompatible orbits. Require exactly one agreement with each of q and q⁻¹ for every distinct factor pair p,q. Search for 15 compatible size-3 orbits or nine compatible size-5 orbits, respectively. Lift any hit to A and verify all degrees, 112 vertices, and girth 6 exactly. Report a miss only for its symmetry class."
  }
}
