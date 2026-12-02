REPORT:
**The hypothesis is ruled out.** All \(17\times512=8{,}704\) root–orientation choices give an 84-vertex graph with independence number **exactly 28**. A counterexample at \(t=27\) would require at most 26.

I enumerated every perfect matching of each root and every size-18 matching by deleting each possible pair of unmatched vertices. Across the 8,704 choices, the number of legal size-18 matchings ranged from 23,015 to 33,996. More decisively, each root had between 18 and 57 perfect matchings that avoided **both** alternating triples on **every** hexagon. For example, for spiral hexagon positions `(2,3,4,5,6,8,17,19,20)`, one such matching has mask `0x1085a4c4c489221`, with bit \(i\) indexing the \(i\)-th lexicographically sorted root edge, starting at zero.

Such a matching gives 19 independent line-graph vertices and leaves a corner available in each of the nine branch triangles, regardless of orientation. This attains 28; no independent set can use more than 19 core vertices or more than one corner per triangle. Thus this entire family satisfies the predicted threshold, without settling the Ramsey identity in general.
