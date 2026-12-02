{
  "action": "deepen",
  "reason": "In 164 benchmark pairs, maximality discarded a positive neighbor, but no pair had both a c-only and a d-only positive neighbor. The diagram symmetry c↔d gives a direct way to test that missing configuration: if x and w are fixed, every c-only positive neighbor is paired with a distinct d-only one.",
  "hypothesis": {
    "idea": "In the same rank-four group with J={c,d}, a symmetric interval may have positive neighbors of x that lose c or d, but none that retain both.",
    "why": "One such ineligible neighbor already certifies positivity above x. The remaining test is exact: x and every eligible upward endpoint must have degree ℓ(w). Symmetry forces the paired losses, not the desired degree equalities.",
    "compute": "Set h=cd and enumerate distinct tops represented by words in a,b,h ending in h, initially through 12 blocks and expanded length 18. Retain J-maximal tops and test all c↔d-fixed maximal x≤w. Compute degrees in the full interval, not the fixed subgroup: delete each letter from a reduced word of every upper vertex, retaining edges of every length jump. For any failure, report explicit x,w, a positive neighbor z, and the complete list of eligible upward endpoints with their degrees."
  }
}
