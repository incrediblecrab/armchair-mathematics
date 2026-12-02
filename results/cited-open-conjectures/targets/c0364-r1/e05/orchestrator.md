{
  "action": "deepen",
  "reason": "Search rank eight without enumerating boundary faces. At an integer hive, the zero rhombus slacks determine the fiber dimension, while three feasible integer displacements certify a fourth hive. Both tests give reusable pruning certificates.",
  "hypothesis": {
    "idea": "Every rank-eight integer hive whose tangent cone has span dimension at least three or lineality dimension at least two belongs to a fiber with at least four integer hives.",
    "why": "The span dimension is the fiber dimension. In dimension two, lineality has dimension two exactly at a relative-interior hive. Thus every counterexample has an integer hive meeting one of these tests, including the planar case that a boundary-only search would miss.",
    "compute": "Search for an integral anchor with slack vector s and two other distinct integer hives on its boundary. Let A map zero-boundary displacements to slack changes. Compute the tangent cone from A_i v >= 0 for each zero slack. If neither dimension test passes, exclude every anchor retaining those zeros: its cone can only shrink. Otherwise count the fiber exactly, stopping at four. If four hives exist, take three distinct nonzero displacements v_j from the anchor and exclude all s' >= max(0,-A v_1,-A v_2,-A v_3) componentwise; the same moves work there. These cuts need no partition-size cutoff: zero sets are finite, and Dickson's lemma precludes infinitely many successive four-hive cuts. For a surviving count of three, return the partitions, the exact base count, and either four affinely independent rational hives or an interior integer hive with the exact doubled count."
  }
}
