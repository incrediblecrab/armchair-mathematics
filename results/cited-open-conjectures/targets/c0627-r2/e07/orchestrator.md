{
  "action": "deepen",
  "reason": "The ten-point B=2,3 cases need no lift search: two disjoint nine-term zero sums suffice on any support. Together they supply every length 0,9,18. If reserved blocks supply every multiple of 9 through their total length 9s, with 2≤s<5, at least 85−9s≥49 terms remain. Tagging 49 gives a zero sum of length 9j, 1≤j≤5. If j≥5−s, complete it to 45 from the reserve. Otherwise j≤s+1, so adjoining this block extends the reserve without a gap. This closes ten points together with the earlier B=1 exclusion.",
  "hypothesis": {
    "idea": "Test eleven-point supports with B=0, the first support size where a length-85 sequence need not contain nine identical terms.",
    "why": "The deficits d_i=8−m_i sum to only three. In the initial mod-3 screen, every coordinate permits two triples of copies except when d_i=3, so only 12 reduced cap patterns are needed per kernel.",
    "compute": "Extend the 5,287 ten-coordinate reduced kernel classes by shortening in reverse and deduplicate. For each kernel, screen for a capped residue of length 15, which triples to 45, or two length-3 residues whose combined counts fit the caps, which triple to disjoint nine-term zero sums. For misses, restore the exact deficits and test lift directions. Certify any surviving explicit lift only by checking every mod-9 kernel residue: since B=0, the indexed coefficient vanishes exactly when no residue x≤m has sum 45."
  }
}
