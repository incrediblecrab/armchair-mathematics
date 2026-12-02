{
  "action": "team",
  "reason": "The evidence favors the (3,3)-vertex conclusion through nine vertices. At order ten, the degree and forest bounds leave exactly three cases up to reversal, so three parallel searches can settle the next order without sampling.",
  "hypothesis": {
    "idea": "Test one case per team: (a,b,q)=(4,6,3), (5,5,3), or (5,5,4), where q counts A→B arcs. All three have c=0.",
    "why": "The respective heavy-arc counts are 9, either 8 or 9, and 9. Both crossing directions must contain a matching of size at least three: deleting a smaller vertex cover would block that direction. Thus q=3 forces a matching, but q=4 need not be a matching.",
    "compute": "Enumerate the heavy B→A forests up to part-preserving isomorphism, retaining isolated vertices, then place the q forward arcs. For each heavy arc e, enumerate partitions X,S,Y with |S|=2 in which e is the only fixed arc from X to Y. Reject immediately if any e lacks a witness. Solve for internal arcs jointly: enforce the degrees, preserve at least one witness per heavy arc, and require strong connectivity after every deletion of at most two vertices. For a survivor, return adjacency masks, all 56 connectivity checks, and an arc-by-arc certificate. Report an exclusion only for branches exhausted."
  }
}
