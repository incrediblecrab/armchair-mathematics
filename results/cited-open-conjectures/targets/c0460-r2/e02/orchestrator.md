{
  "action": "deepen",
  "reason": "A two-subdivision bound could turn the search over all corridor lengths into a finite, exact test for each core. It targets the actual margin, not just the leaf screen.",
  "hypothesis": {
    "idea": "Inserting two vertices into one edge raises radius by at most one. On a corridor already containing a degree-two vertex, this raises R by exactly one. Thus shortening such a corridor by two preserves any strict counterexample whenever the shortened graph remains simple.",
    "why": "Take an old center c. If the edge endpoints are equally far from c, no shortest path from c uses the edge. Otherwise call the nearer endpoint a. Move one step from c toward a, or onto the first inserted vertex if c=a. Old shortest paths using the edge can be chosen with a common prefix to a, so the move offsets one of the two added steps. Paths avoiding the edge cost at most one extra step, and the new vertices are within the same bound.",
    "compute": "Verify the lemma, then enumerate connected leafless multigraph cores of minimum degree at least three, starting with cycle rank at most six. For each core it suffices to test corridor lengths 1, 2, 3 and loop lengths 3, 4, rejecting nonsimple expansions. Prune with the existing screens; for survivors compute every eccentricity by BFS and group R by endpoint-degree pair. A completed rank range excludes every subdivision in that range, with no length cutoff assumption."
  }
}
