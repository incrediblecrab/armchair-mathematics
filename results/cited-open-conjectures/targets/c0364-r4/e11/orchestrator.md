{
  "action": "synth",
  "reason": "Search for a marked hive rather than a planted triangle. This avoids reconstructing the 15,996 missing records and gives an exact rank-eight test that also covers one-sided growth from collinear base hives.",
  "hypothesis": {
    "idea": "Search two cases: an integral base hive whose tight rhombus normals have rank at most 19, or a rational hive on the same integral boundary whose tight normals have rank at most 18. Compute ranks in the 21 interior coordinates with boundary fixed.",
    "why": "The smallest face containing the marked hive has dimension 21 minus its tight-normal rank. The rational test therefore detects dimension at least three. In dimension two, the integral test detects exactly a relative-interior lattice point, which forces H(2)=6+I>6 when H(1)=3. Together the tests miss neither failure mode.",
    "compute": "Run the integral case first. Require three distinct integral hives on one boundary, with one designated anchor A. If the marked hive violates the rank bound r, extract r+1 independent tight rows and require at least one of those rows to have positive slack in the next solution. If four integral offsets w from A are found, require some anchor slack s_i(A)<max_w(−(Rw)_i); this blocks all anchors admitting those four offsets, not just the current boundary. For a survivor, give the partitions and an independent exhaustive base count, then certify failure by an exact doubled count in dimension two or four affinely independent rational hives in higher dimension."
  }
}
