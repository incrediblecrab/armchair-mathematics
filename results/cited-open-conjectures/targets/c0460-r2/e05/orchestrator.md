{
  "action": "deepen",
  "reason": "The rank-54 budget first loses slack at direct degree 11. The current bound counts one star per direct component; a breadth-first tree can retain that star and also count the effect of many high-degree vertices in the same component.",
  "hypothesis": {
    "idea": "In each direct component C, choose a breadth-first tree rooted at a vertex of maximum direct degree, then extend the forest as before. If a diameter path of the resulting spanning tree misses q vertices of C, then for every integer A≥1, q≥Σ_{v∈C} min(A,(a_v−5)₊)/(A+6), where a_v is direct degree.",
    "why": "The path intersects C in at most two BFS arms, so it contains at most six vertices in any three consecutive BFS levels. A path vertex therefore has at most five direct neighbors on the path, and a missed vertex has at most six neighbors on it. Counting edges between the two sets gives Σ_{v on path}(a_v−5)₊≤6q; the missed vertices contribute at most Aq to the truncated sum. For A=6 this certifies half a missed vertex per degree-11 vertex, regardless of rank.",
    "compute": "Combine this bound with the existing star bound by taking their maximum, not their sum, within each component. Keep the protected corridor and tail leaves separate. Start with A=6 and exact rational mixture weights at ranks 53 and 54, then sweep upward to the first surviving profile. Test whether that profile admits a simple direct graph with the required endpoint-degree pairs before assigning corridor lengths."
  }
}
