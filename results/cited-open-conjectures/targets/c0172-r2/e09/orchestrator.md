{
  "action": "synth",
  "reason": "Use the singleton seam intersections as constraints in a second gluing. The key is to expose only vertices already covered by guards: new neighbors then cannot rescue an invalid coloring of the first disk, so its forced seam word survives.",
  "hypothesis": {
    "idea": "Two disks that each force an internal seam word may have disjoint color languages on a different, exposed boundary path. In the explicit 31-vertex disk, start with the path (7,8_R,9_R,a_R,b_R). All five vertices touch guarded right-hand faces, while the two uncovered boundary vertices stay off the path.",
    "why": "In any coloring after gluing, each original guard still forces its face to be rainbow. Recoloring each guard with the missing fourth color satisfies its three corners. Deleting the new shore therefore preserves validity on the old disk: only covered path vertices lose neighbors. Thus its internal word is still 01201232 up to renaming, and conditioning on that word is exact rather than an extra restriction.",
    "compute": "Enumerate the exposed-path words of the explicit disk with its internal seam pinned to 01201232. Repeat on covered boundary arcs of other singleton-intersection disks. Index the languages by path length, test both orientations against ordinary and composite shores, and exclude identifications sharing a nonpath edge. For any empty intersection, output the glued face list and verify it independently with an unrestricted four-color CNF and a checkable UNSAT proof."
  }
}
