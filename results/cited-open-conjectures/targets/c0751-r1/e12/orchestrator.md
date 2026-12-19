{
  "action": "extremes",
  "reason": "Four is the smallest possible level count for an all-even set. If two parallel planes cover S, choose a projection injective on each layer, then vary the normal to slide one layer’s projected values past the other’s. First contact identifies exactly one pair, so the counts before and at contact differ by one. This makes (4,4,4) the tightest possible profile for three independent normals.",
  "hypothesis": {
    "idea": "Search for a counterexample with three independent four-level normals, allowing arbitrary real gaps. After an affine coordinate change, it is a subset of a 4×4×4 grid, not necessarily equally spaced.",
    "why": "Each coordinate-plane shadow must itself be all-even and occupy all four rows and columns. If no such planar mask exists, that rules out even two independent four-level normals for any counterexample, regardless of its size.",
    "compute": "Enumerate even 4×4 masks up to row reversal, column reversal and transposition. Normalize each axis to (0,1,a,b) with 1<a<b. At a secant slope with odd count under the currently forced parallelisms, every solution must merge two more projected levels: branch on the corresponding parallel-secant determinant vanishing and prune by exact real feasibility. Join surviving planar masks in triples with shared axis parameters and search their compatible 3D occupancies. Keep gaps symbolic so special coplanarities are not missed. Certify any candidate by exact counts for generic normals, single-secant directions and cross products of nonparallel secants."
  }
}
