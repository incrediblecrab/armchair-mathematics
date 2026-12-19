{
  "action": "deepen",
  "reason": "The mixed two-ring sectors have a small, specific search target: 258 unresolved rotation classes at length four and 332 at length five. The restricted transfers missed these classes, but no test yet shows that any corresponding graph fails.",
  "hypothesis": {
    "idea": "A cyclic sector word may force a seam vertex or the hub to see too few colors in every coloring. Test the unresolved length-four classes first, with no port precoloring or port-color inequalities.",
    "why": "The distinction is whether the sectors admit a single coloring that works after the cycle closes. A failed first-rung precoloring cannot decide that, and the hub need only meet its actual threshold, not see all four colors.",
    "compute": "Build each representative as a final graph and solve its exact neighborhood constraints. For a satisfying assignment, recount the colors on every open neighborhood; do not extrapolate to other sector words without a witness transfer. For an unsatisfiable instance, output the sector word, a simple plane embedding with triangular bounded faces, and a checkable UNSAT proof for the unrestricted formula. If all representatives pass, use their witnesses to guide an exact transfer that retains seam colors and unions neighbor-color masks at both ends and the hub before testing the closing thresholds."
  }
}
