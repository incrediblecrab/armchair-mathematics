{
  "action": "deepen",
  "reason": "Rank eight can be searched without enumerating triangles or counting 254 hives at scale 21. A single integral hive can witness either failure mode, including the unresolved one-sided growth in the collinear case.",
  "hypothesis": {
    "idea": "Every rank-eight integral hive whose fixed-boundary tangent cone spans at least three dimensions, or contains a two-dimensional linear subspace, shares its boundary with at least three other integral hives.",
    "why": "The tangent cone spans the dimension of the fiber. In dimension two it contains a plane exactly when the anchor hive is relative-interior. Thus, at base count three, the first condition detects excess degree and the second detects exactly the quadratic failure by reciprocity. Base counts one and two cannot trigger either condition, by their known stretching laws.",
    "compute": "Allocate 48 runs to an exact search over realizable integral anchor slacks s. With D the fixed-boundary rhombus matrix, compute K={y:(Dy)_i>=0 whenever s_i=0}. If neither dimension condition holds, exclude every positive support contained in supp(s): removing positive rows from the support only shrinks K. Otherwise enumerate integral offsets u satisfying s+Du>=0, stopping at three distinct nonzero offsets. Those offsets exclude every future s' dominating max(0,-Du1,-Du2,-Du3) componentwise, since all four hives persist. These cuts need no partition-size cutoff: support cuts are finite, and Dickson's lemma precludes an infinite sequence of new offset cuts. If enumeration exhausts before finding three offsets, retain the actual boundary and exhaustive base list; compute exact stretch counts starting at M=2 and continuing through 21 until both laws are excluded."
  }
}
