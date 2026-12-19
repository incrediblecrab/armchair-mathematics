{
  "action": "swarm",
  "reason": "A cycle has R = rad when its length is even, so a promising target is a modification that lowers R by more than one while preserving radius. An independent search should test whether less cycle-like graphs do better.",
  "hypothesis": {
    "idea": "Look for graphs where edges joining vertices of very different degrees are concentrated in a small region, leaving the radius controlled by long paths elsewhere.",
    "why": "Writing I = sum over edges uv of (1/sqrt(d_u) - 1/sqrt(d_v))^2 gives the exact identity 2R = n - I. A violation occurs precisely when I > n - 2rad + 2. Thus degree disparity helps only if its gain exceeds the cost in extra vertices or lost radius.",
    "compute": "In parallel, enumerate small connected graphs to identify near-extremal structures; vary path lengths and parities in cycles and theta graphs with localized hubs or chords; and search by edge edits maximizing rad - R. For any apparent violation, output an explicit graph, its eccentricities from all-source BFS, and edge counts by endpoint-degree pair. Use those counts to give the exact radical sum for R and prove the strict inequality with rational upper bounds."
  }
}
