{
  "action": "deepen",
  "reason": "The zero-fan case at n=11 need not be covered all at once. If no family of size 1431 can contain a given triangulation, its entire dihedral orbit can be removed. Each removal makes the next certificate easier.",
  "hypothesis": {
    "idea": "Repeatedly removing certified orbits bounds every fan-free intersecting family of the 11-gon by 1430. Start with triangulations having exactly two ears.",
    "why": "Every two-ear triangulation has a path as its triangle dual, just like a fan. Inclusion–exclusion over its chords therefore gives the same count of triangulations meeting it. For a nonfan two-ear anchor, the initial pool of 3423 compatible nonfans splits by its two ear chords into 429 containing both, 999 containing each one alone, and 996 containing neither. This gives many anchors on which to try the decagon matching construction.",
    "compute": "For each remaining anchor orbit, take the surviving masks meeting its representative, including the representative itself. Try to partition them into at most 1430 pairwise chord-disjoint bins: match the two exclusive sides, then assign neither-ear masks to compatible bins. Allow two bins of slack over 1428. Remove an orbit only after verifying the partition, and retry stalled anchors after each removal. For later anchors, try every pair of their ears. Retain the orbit order and bin masks for replay. If peeling stalls, test the residual pool for 1431 distinct pairwise-intersecting masks; a failed matching is not a counterexample."
  }
}
