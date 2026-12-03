{
  "action": "synth",
  "reason": "The last search found that two uncovered components had very different effects on the same parity rectangle. Gluing patches along a path lets us test whether two components can eliminate complementary colorings, while retaining the exact information needed to certify incompatibility.",
  "hypothesis": {
    "idea": "Two one-hole disks, each admitting its chosen parity filling, may have disjoint sets of feasible color words on a shared outer-boundary path after the uncovered stars on both sides are enforced.",
    "why": "If every seam vertex lies on a guarded triangle, it already sees three colors when the guard takes the missing color. The filled halves then glue if and only if their seam words agree up to one global color permutation. A disjoint pair is decisive, unlike a missing pair of projected rim types.",
    "compute": "Index asymmetric one-hole patches by their words on induced boundary paths of 3–6 edges. For each orientation and length-2 or length-3 filling, compute the seam words both with and without uncovered-star tests. Compare equal-length paths in both directions, prioritizing pairs whose word sets intersect when either side is relaxed but are disjoint when both are enforced. For any miss, reconstruct the glued graph, verify simplicity and triangular bounded faces, and independently certify that it has zero unrestricted four-color maps."
  }
}
