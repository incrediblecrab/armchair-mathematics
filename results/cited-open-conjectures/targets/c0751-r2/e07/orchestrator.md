{
  "action": "deepen",
  "reason": "Eight points is the first size not ruled out by the two-plane obstruction, and at that size parity forces the entire pattern of projection counts. This makes a coordinate-free search possible, without assuming a grid, a prescribed shadow, or general position.",
  "hypothesis": {
    "idea": "Test whether any eight-point spatial configuration realizes the forced pattern: six occupied lines in every secant direction and four occupied planes at every cross-product normal.",
    "why": "On the eight labels, group points lying on the same line parallel to a secant d. The partition loses a positive even number of blocks relative to eight. Passing to planes parallel to span(d,e), for an independent secant e, merges at least one more block. The plane partition must still have an even number of blocks and at least four. Thus the two losses from eight are exactly two and four. The same argument excludes every smaller size.",
    "compute": "Enumerate up to relabeling. A direction class is either one collinear triple or two disjoint pairs: 266 choices in total. Exact-cover the 28 pairs by these classes. Select four-block plane partitions so that each contains whole direction classes or none of their pairs, and every two classes occur together in exactly one selected partition. Test surviving diagrams for exact real realizability, pinning an affine basis and enforcing the prescribed parallelisms and coplanarities, including nonincidences. For any realization, independently count projections at every secant and cross-product stratum; if no diagram survives, report the general lower bound of ten points."
  }
}
