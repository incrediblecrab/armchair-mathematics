{
  "action": "deepen",
  "reason": "At (9,4), the last round excluded only two of 21 possible two-blue-edge patterns inside S. The other 19 can be tested without assuming that either internal edge also repairs Q: all 290 interblock edges remain free.",
  "hypothesis": {
    "idea": "An avoiding K28 has consecutive blocks of sizes (7,9,5,7), with the first, third and fourth blocks red cliques and exactly two blue edges in the nine-vertex block S.",
    "why": "On local ranks 0–8 in S, the pair must hit both alternating orientations and contain separated edges u<v≤x<y. These conditions leave 21 pairs; only two have been ruled out. A crossing edge can break a path on Q without changing the pair in S.",
    "compute": "Test the remaining 19 pairs as assumptions on one shared SAT instance. Forbid every blue monotone four-cycle. For each directed red edge u→v assign a rank in 1–7, requiring rank(u,v)>rank(v,w) whenever v→w is red and w lies strictly between u and v. This excludes exactly the red alternating nine-paths in either orientation. For any model, output its blue adjacency rows and independently count (F,R,C) on all 6,906,900 nine-subsets and 20,475 four-subsets; only (0,0,0) certifies R>28. If all 19 are UNSAT, retain the outer cliques and drop the two-edge restriction on S."
  }
}
