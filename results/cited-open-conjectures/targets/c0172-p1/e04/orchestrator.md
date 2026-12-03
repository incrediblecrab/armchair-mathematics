{
  "action": "deepen",
  "reason": "The two-hole searches found parity rectangles with just one surviving joint type. Rather than sample more fixed frames, search for hole locations and guards together: each surviving coloring can rule out every placement it solves, not just the one that produced it.",
  "hypothesis": {
    "idea": "An asymmetric nonstack disk has two guarded-path holes whose parity requirements are incompatible once a connected component of at least eight uncovered vertices must satisfy its own neighborhood constraints.",
    "why": "On a fixed triangulated disk, a frame coloring extends exactly when each guarded face is rainbow, each hole rim belongs to its oriented parity support, and each uncovered vertex passes its original neighborhood test. This last test is exact: deleting a hole diagonal changes no uncovered star. Covered corners can all be satisfied simultaneously by giving each guard the missing color.",
    "compute": "Use a Boolean master search on nonstack disks to select two interior diagonals with no common incident face, their hole orientations and parities, and optional guards on remaining faces. Favor uncovered components meeting both rims. For each proposal, solve for a frame coloring. If one exists, exclude every placement to which that coloring extends using the three exact tests above. If none exists, expand the holes with paths of length 2 or 3, publish the plane rotation system, check simplicity and every bounded face, and independently certify UNSAT for the unrestricted four-color neighborhood constraints on the final graph."
  }
}
