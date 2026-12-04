{
  "action": "deepen",
  "reason": "The fan census showed that each tested disk accepts at least one proper three-color trace on its seam. It did not show that a second disk accepts the same trace. A fully marked cap makes that compatibility question exact and gives a way to rule out whole classes of caps without enumerating them.",
  "hypothesis": {
    "idea": "Glue a partially marked disk A to a fully marked disk B along a common boundary path P. Search for a pair with disjoint seam-trace sets.",
    "why": "Every triangular face of B has a tip, so its original corners must be rainbow. Conversely, any proper four-coloring of the cap core extends by giving each tip the missing color. This satisfies every cap vertex, including the seam. Thus A need only satisfy vertices off P, and the glued graph is colorable exactly when the two sides admit a common trace.",
    "compute": "Start with 4–8 seam vertices. For each tested A and marking, compute R, the proper four-color traces on P that cannot satisfy A off P. Prune R by Kempe swaps: for each trace and color pair, there must exist a noncrossing partition of the terminals carrying those colors, with adjacent such terminals in the same block, for which swapping any union of blocks stays in R. Actual cap components give such a partition, so iterate to a fixed point; an empty set rules out every fully marked cap. For survivors, enumerate triangulated cap cores and test whether their entire proper trace set lies in the survivor. For any hit, reject duplicate seam chords, list the assembled faces, and independently certify unsatisfiability from the actual open neighborhoods."
  }
}
