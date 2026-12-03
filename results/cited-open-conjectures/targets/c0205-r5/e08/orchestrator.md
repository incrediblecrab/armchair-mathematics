{
  "action": "deepen",
  "reason": "The two-cap construction suggests a specific heavy tree, but simply joining the caps cannot work. There is an exact obstruction even after permuting the forward matching. Keep the tree and search the light arcs without that matching restriction.",
  "hypothesis": {
    "idea": "At k=3, take adjacent centers L∈Y and R∈X and attach three disjoint arms of length 1 or 3 to each center. Alternate X and Y along each arm and orient every tree edge Y→X. Use these as exactly the heavy arcs. Test all arm-length profiles up to reversal from n=12 through n=20. The all-length-3 tree is the heavy pattern obtained by joining the caps of the three-bag-pair construction.",
    "why": "On each arm, select its first edge and then every other edge. This covers every noncenter vertex exactly once and uses three arcs out of L and three into R. If the light arcs contain a perfect matching from X−{R} to Y−{L}, their union with the selected edges contains three internally vertex-disjoint L→R paths avoiding L→R. Thus the center arc cannot be critical. This rules out every permutation of the ordinary forward matching, but not light-arc sets with repeated endpoints or arcs incident with the centers.",
    "compute": "For each tree, solve for loopless light arcs with (out,in)=(3,4) on X and (4,3) on Y. Require a private ordered cut (P,S,Q), |S|=2, for each tree edge, starting with L→R; leave all light arcs otherwise unrestricted. Enforce strong 3-connectivity by adding violated cut constraints. For any solution, output adjacency masks, verify strong connectivity after every deletion of at most two vertices, and list the private cuts for the tree edges. Every light arc is critical by degree. If infeasible, distinguish exhausted profiles from timeouts."
  }
}
