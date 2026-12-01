{
  "action": "deepen",
  "reason": "The two-plane exclusion gives a controlled baseline: add one point whose incidences destroy the cover. A large class of such extensions admits an exact optimization over realizable matroids, rather than a relaxation of the incidence counts.",
  "hypothesis": {
    "idea": "Start with a simple rank-four two-plane deletion. Place a new point e on selected old planes, but on no old line. Select neither covering plane, and require that no two selected planes share an old line. Prioritize deletions where the points exclusive to each covering plane span rank three; otherwise adding e cannot destroy that cover.",
    "why": "The selected planes together with the top form a modular cut, so every allowed selection defines a matroid extension. Relative to freely adding e, selecting H replaces H by H∪{e} and removes the separate planes L∪{e} for old lines L⊂H. No old line is consumed twice. Thus the changes to the line–plane incidence counts add, even when selected planes share a point.",
    "compute": "For total sizes 14–30, compute the free-extension Γ and each single-plane correction from the rank-four flag formula. At each fixed-size rational separator, minimize the sign-adjusted Γ value using binary plane variables with Σ_{H⊇L} y_H≤1 for every old line L. Start with the smallest free-extension margins. For adverse selections, check that every plane complement has rank four, which rules out any two-plane cover. Rebuild the actual dual flats, solve DH*=V exactly, and report a counterexample only if the square-free H* has fewer nonpositive roots by Sturm count than its degree. A reversed separator sign alone is not a hit."
  }
}
