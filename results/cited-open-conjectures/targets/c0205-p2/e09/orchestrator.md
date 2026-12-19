{
  "action": "team",
  "reason": "Split all 14 surviving order-15 parameter tuples into three disjoint searches. The nine with p+ℓ=3 reuse the order-14 witness-mask test. In the other five, any witness using both low sides has a defect budget of at most one, so those witnesses can be tested rather than assumed absent.",
  "hypothesis": {
    "idea": "Search (1) p=0, ℓ=3; (2) p=1, ℓ=2; and (3) p+ℓ∈{4,5}. In the first two lanes, every heavy edge needs an all-high-side witness. In the third, enumerate the tightly constrained both-low witnesses as well.",
    "why": "For a both-low witness U×W, let A be its low rows and C its low columns. There are no low-low edges from A to C. Expansion on A and C gives |U|+|W| ≤ r+s−6+|N_LL⁺(A)|+|N_LL⁻(C)| ≤ r+s−6+ℓ. The required sum is 13, so the total gap is p+ℓ−4. At gap zero, every low-low edge touches A or C, each endpoint outside A∪C has degree at most one, and the high parts of U and W are forced: they are exactly the high nonneighbors of C and A, respectively. At gap one, only one unit can be lost across all these inequalities.",
    "compute": "Enumerate degree-marked heavy forests up to color-preserving isomorphism. Include high-high matching entries in every neighborhood, but do not require witnesses for those entries. Pair mixed blocks only when their witness masks, supplemented in lane 3 by both-low witnesses from the same layout, cover every heavy edge. Contract each compatible diagonal matching. For any candidate, return explicit arcs, degree pairs, strong-connectivity results for all 121 deletion sets, and a sole-crossing cut for every arc. Report unfinished tuples separately from exhaustive exclusions."
  }
}
