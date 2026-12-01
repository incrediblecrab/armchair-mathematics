{
  "faithful": true,
  "refutes_paper": true,
  "known": true,
  "plausible_witness": true,
  "verdict": "known",
  "paper_statement": "Conjecture 1.5 (Yeo [23]). Every regular c-partite tournament G with c ≥ 5 contains a (p, |V (G)| − p)-cycle-factor for every 3 ≤ p ≤ |V (G)| − 3.",
  "reason": "Section 1 defines the tournament as “an orientation of a complete c-partite graph” and the factor as “two vertex-disjoint cycles of lengths p and q that together cover all vertices”; the restriction “r ≥ r0” appears in Theorem 1.7, not in Conjecture 1.5. The seven singleton classes satisfy c = 7 ≥ 5, and {1,2,4} and its negatives partition the nonzero residues modulo 7, giving exactly one arc per pair and indegree and outdegree 3 everywhere; p = 3 lies in the required interval [3,4]. A directed triangle’s three steps must sum to 7, forcing them to be 1, 2 and 4; starting with step 1 gives precisely the translates of {0,1,3} and {0,1,5}, fourteen triangles in all. In the first representative’s complement 6 is a sink, and in the second’s 2 is a source, so no complement admits a directed 4-cycle. This is the seven-vertex Paley tournament, Reid’s known exception for complementary cycles, also covered by Volkmann’s cited classification [16], “All regular multipartite tournaments that are cycle complementary”.",
  "check_next": "Compare Yeo [23]’s original wording with the quoted Conjecture 1.5 before attributing the omission of the seven-vertex exception to Yeo."
}
