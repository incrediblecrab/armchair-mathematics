{
  "action": "deepen",
  "reason": "A two-shift cover makes the exact family-size problem a weighted bipartite min-cut. Every family containing a two-element witness mask has such a cover, and the same cut gives an upper bound when the smallest mask is larger.",
  "hypothesis": {
    "idea": "Test whether the unresolved n=29 cases admit any excess over 2^d, using two-shift cuts inside an exact search anchored at a smallest selected mask.",
    "why": "For shifts a,b, split masks meeting {a,b} into those containing only a, only b, or both. The last class is compatible with every mask in the three classes. Within either one-sided class all masks intersect, so disjointness conflicts occur only across the two sides. The exact optimum on these three classes is their total multiplicity minus the minimum weighted vertex-cover cost.",
    "compute": "For each unresolved D up to affine equivalence, enumerate distinct holes and aggregate by witness mask, discarding singleton masks since they force a canonical bound. Anchor at each possible smallest mask M up to rotation; retain only masks meeting M of size at least |M|. For a,b in M, add the full weight of masks missing both shifts to the cut optimum. Prune if this is at most 2^d. Otherwise branch on including or excluding a mask missing both, deleting disjoint masks on inclusion, until the cut is exact. For any strict excess, retain D and the selected masks, regenerate their holes, and verify pairwise mask intersection and the strict count directly."
  }
}
