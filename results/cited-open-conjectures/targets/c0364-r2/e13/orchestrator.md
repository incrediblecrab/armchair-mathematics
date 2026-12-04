{
  "action": "deepen",
  "reason": "The unmatched rank-eight class is narrow enough for a direct tableau count. This avoids assuming that a four-tableau seed can be subtracted, which fails even on the known coefficient-61 control.",
  "hypothesis": {
    "idea": "Every remaining unmatched boundary with minimum Horn margin 2 and q≥2 admits at least four LR tableaux. Test this without bounding p, q, or the partition gaps.",
    "why": "In the crystal LR rule, a tableau of shape (p+q,q,q) has q height-three columns followed by p singletons. The triples form a componentwise chain in the 56 three-subsets of [8], covered by just 6,006 maximal chains. At fixed weight ν−λ, the triple multiplicities determine every singleton multiplicity, so distinct triple-count vectors certify distinct tableaux.",
    "compute": "For each chain encode nonnegative triple counts summing to q. Recover singleton counts by subtracting triple incidences from ν−λ; enforce nonnegativity and the weak row across the triple/singleton junction. Read columns right to left, top to bottom, requiring dominance starting at λ. It suffices to check endpoints of identical-column runs: gaps vary linearly between whole columns and cannot dip below both endpoints within one column. First reproduce 61 on the control, deduplicating by triple-count vector across chains. Then search the residual boundaries with one feasible anchor. Whenever three alternatives are found, exclude all anchors where those same three vector displacements remain feasible, allowing alternatives on other chains. If enumeration gives exactly three, certify the boundary by listing them and exhibiting four affinely independent rational hives to rule out both stretching laws by degree."
  }
}
