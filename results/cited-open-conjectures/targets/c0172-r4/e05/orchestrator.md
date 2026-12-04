{
  "action": "deepen",
  "reason": "A four-vertex boundary is the smallest cycle separator beyond the certified triangular interfaces. Exact profile closure can test arbitrarily long sequences of such separators, rather than increasing the parent order by one.",
  "hypothesis": {
    "idea": "Repeated replacements along a quadrilateral boundary may force incompatible neighborhood-color requirements even when each short sequence admits a coloring.",
    "why": "Gluing a fresh vertex onto two consecutive boundary edges replaces their shared vertex and keeps the boundary length fixed. The retired vertex must now pass its final test, which can restrict the jointly attainable states of the four surviving vertices.",
    "compute": "Start from a marked or unmarked triangle. Glue a fresh vertex to every vertex of a nonempty proper boundary path, keeping the new boundary length at most four. Independently stellate any subset of the new fan faces. Saturate profiles recording jointly attainable boundary colors, seen-color sets, and degrees capped at three, with all interior vertices satisfied. On each marked face require distinct corner colors and use the missing color at its center. At every reachable profile test whether one state satisfies all boundary vertices simultaneously. Retain predecessors: on failure reconstruct the face list and independently certify zero valid maps on the expanded graph. If closure succeeds, report the profile and transition counts as a bound for this family only."
  }
}
