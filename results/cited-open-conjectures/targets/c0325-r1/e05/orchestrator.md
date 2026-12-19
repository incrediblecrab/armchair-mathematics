{
  "action": "deepen",
  "reason": "At 18 hyperplanes, any minimal rank-three counterexample must have type (1,7,10) or (1,8,9) and be all-unsafe. Test orientability during the search rather than after enumerating incidence covers: a real realization must admit a sweep by a line.",
  "hypothesis": {
    "idea": "One of these two types admits a real all-unsafe wiring diagram after taking the singleton hyperplane as the line at infinity.",
    "why": "Parallel classes must be monochromatic by independence. Every finite crossing reverses a contiguous block of wires with exactly one red or exactly one blue wire, by niceness. A wire is unsafe precisely when it is the singleton at a crossing with at least two wires of the other color.",
    "compute": "Encode the sweep as a constraint problem, first for (7,10), then (8,9). Start with ordered monochromatic parallel classes; end with the class order reversed and each internal order unchanged. Require each nonparallel pair to cross exactly once, no parallel pair to cross, and every wire to have an unsafe witness. Retain a checkable proof for any infeasible type. For survivors, seek exact line coordinates and verify the flats; a wiring diagram alone is not a real realization. For each realized candidate, enumerate bases up to antipodes: discard bases without three walls, then certify either a wrong histogram or two incomparable minimal common upper bounds at every remaining base."
  }
}
