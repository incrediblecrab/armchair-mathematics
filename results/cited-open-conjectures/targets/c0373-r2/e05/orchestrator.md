{
  "action": "deepen",
  "reason": "At n = 1568 the shoulder is still above the sufficient 3/8 barrier at depth 8. Testing the whole row through depth 9 can distinguish a slow but harmless crossing from an instability at an untested site.",
  "hypothesis": {
    "idea": "Every entry of the n = 1568 row stays positive through depth 9, and the whole row reaches the 3/8 barrier by then.",
    "why": "The tested shoulder band crosses by depth 9, but its maximum need not be the whole-row maximum. A full scan tests that assumption without extrapolating from the band.",
    "compute": "Use exact Toda or Gessel counts on the left and certified occupation bounds on the right, extending the exact prefix wherever the bounds are inconclusive. Propagate outward-rounded q intervals at every site and record the whole-row maximum at each depth. If depth 9 misses the barrier, continue: q > 3/8 is not a failure. For any suspected negative entry, reconstruct its full input stencil exactly and report n, k, depth, and the negative integer iterate. Reuse the prefix tables to close rows 1281 and 1282."
  }
}
