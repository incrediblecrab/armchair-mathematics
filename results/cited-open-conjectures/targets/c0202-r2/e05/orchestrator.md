{
  "action": "deepen",
  "reason": "The sampled cuts tested a few prefixes at a time. A bounded-offset SAT search can test all prefixes symbolically without encoding the entire gap between consecutive necklaces. Start at prime lengths so no nonconstant predecessor is exceptional.",
  "hypothesis": {
    "idea": "At some dyadic cut, one half has a canonical rank close to the cut while the other half is occupied but has no canonical rank equally close.",
    "why": "At a cut c=(2m+1)2^k, the nearest canonical ranks c−1−i and c+j are consecutive, and their Gray words differ in one bit exactly when i=j. To force unequal offsets, only the nearer offset must be bounded; the farther one can be arbitrarily large within its half.",
    "compute": "For n=43,47,53 and each k, leave m symbolic. Search both orientations for an offset d≤min(31,2^k−1) with a canonical rank on one side, a canonical rank somewhere in the opposite half, and no canonical rank at offsets 0 through d on that opposite side. Certify each noncanonical rank by an existential strictly lower-rank rotation. For any hit, recover the actual nearest endpoints r,s, verify C(g(r))=r, C(g(s))=s and H(r+1)=H(s), then compute the minimum rotation distance. Report a counterexample only if that minimum exceeds one. If UNSAT, record the exact lengths, cuts and offset bound excluded."
  }
}
