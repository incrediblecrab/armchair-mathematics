{
  "action": "deepen",
  "reason": "The missing seed makes the BC-only result unusable as a control. Search reproducible frames directly for an empty even/even rectangle: each even rim needs adjacent colors distinct and at least one opposite pair equal, so four equality branches cover the entire rectangle.",
  "hypothesis": {
    "idea": "Several nearby diagonal changes, together with a guard choice, may eliminate all four branches even when no single flip does.",
    "why": "A surviving exterior coloring can rule out many designs at once. After a flip, the same coloring still works exactly when both rims pass, every guarded triangle is rainbow, and every vertex off the rims that sees too few colors has an incident guard. Giving each guard its triangle's missing color then repairs all three corners.",
    "compute": "Start with three concentric 6-cycles indexed cyclically 0–5, join matching indices, cap the innermost cycle by a hub, and split each annular cell by the diagonal from outer i to inner i+1. Leave cells i=0,3 of the inner annulus unsplit as the two ordered holes. Enumerate legal flip sets near the holes in increasing size, fixing both rims and recording facial walks. Search guard masks by ruling out every mask covered by each surviving exterior map; impose no properness elsewhere. If all four equality branches fail for one design, fill both holes with guarded length-two paths, verify the bounded facial walks, and independently count unrestricted valid four-color maps on the final graph."
  }
}
