{
  "action": "deepen",
  "reason": "Conjugation preserves the exact base coefficient but does not commute with stretching. The 165,530 base-three ribbon triples therefore supply candidates whose conjugates are not covered by the doubling checks. A normalized nine-row ribbon of area 18–27 has width 10–19, so conjugation reaches those ranks without a new base-three search.",
  "hypothesis": {
    "idea": "A conjugate ribbon triple has three integer hives but a hive fiber of dimension at least three, or a planar fiber containing an interior integer hive.",
    "why": "Either condition contradicts both proposed laws. Testing dimension directly can detect failure even when the doubled coefficient is 5 or 6.",
    "compute": "Transpose all three partitions, deduplicate, and process by increasing rank and area. At one integer hive h, form A from its tight rhombus inequalities on the internal coordinates. Solve the exact LP maximizing sum(z) subject to Av >= z and 0 <= z <= 1. Homogeneity lets every slack that can open reach 1 simultaneously, so the rows forced to zero give the affine hull. If its dimension is at least three, output the partitions, the exact base count, and four affinely independent rational hives. In dimension two, test the three integer hives for relative interior and compute the exact doubled count for any hit."
  }
}
