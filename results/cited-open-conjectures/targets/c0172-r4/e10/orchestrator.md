{
  "action": "deepen",
  "reason": "The standalone search is complete through parent order 18, but the triangular-patch test stops at 15. Closing that gap would cover arbitrarily large assemblies of the tested pieces, not just one more parent order.",
  "hypothesis": {
    "idea": "Every marked triangular patch obtained by choosing an outer face of a 4-connected sphere triangulation of orders 16–18 admits a coloring with a rainbow outer triangle in which every vertex, including each corner, sees at least three colors inside the patch.",
    "why": "Such a patch can replace a stellation center: permute its colors to match the marked triangle. Only the three corners lose the center as a neighbor, and the patch itself satisfies all three. This replacement can be iterated.",
    "compute": "Process parents by increasing order. For each outer-face orbit and realizable untouched set U, test the maximal marking of bounded faces disjoint from U. Require the outer face and all marked faces to be rainbow, and test the open neighborhood of every vertex in U, including outer corners. Reuse each witness for every unmarked outer-face choice on which it is rainbow. If a patch fails, retain its exact boundary profiles, including nonrainbow tuples and neighbor-color sets; test it against certified deletion cores. Count a counterexample only if an explicit glued graph has zero valid maps under the original definitions."
  }
}
