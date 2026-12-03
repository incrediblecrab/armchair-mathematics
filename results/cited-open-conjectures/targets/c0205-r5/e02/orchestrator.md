{
  "action": "team",
  "reason": "At k=3, order 9 is the first unresolved order. Its two degree partitions admit different reductions, so test both without symmetry restrictions and use the third search on order 10.",
  "hypothesis": {
    "idea": "Test three cases: (|X|,|Y|,n)=(4,5,9), (4,4,9), and (5,5,10), always with X and Y disjoint.",
    "why": "Let q count X→Y arcs and h count heavy arcs. In the first case, a matching across X→Y gives q≥3, summing outdegree excess over Y gives h−q≥5, and the heavy-forest bound gives h≤8. Thus the forward arcs are exactly a 3-matching and the heavy arcs form a spanning tree. In the second case, deleting the lone vertex outside X∪Y gives q≥2 by the vertex-cover argument. There are at least 32 arcs, and exactly 24−q are nonheavy, so h≥10. Test this case directly rather than assuming the forest bound extends to split copies of that vertex. The balanced order-10 case allows slack absent from the first case.",
    "compute": "Fix the matching only in the first case. In each case impose the exact degree classes and require every partition P,S,Q with |S|=2 and P,Q nonempty to have a P→Q arc. For each present heavy arc require a witness partition in which it is the sole P→Q arc. Independently verify any model by deletion and reachability; return its arc list, degree pairs, and a separator witness for every arc deletion. Distinguish exhaustive exclusion from timeout."
  }
}
