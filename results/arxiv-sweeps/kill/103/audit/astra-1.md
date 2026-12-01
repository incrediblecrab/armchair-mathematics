{
  "faithful": true,
  "refutes_paper": true,
  "known": true,
  "plausible_witness": true,
  "verdict": "known",
  "paper_statement": "Conjecture 1.5 (Yeo [23]). Every regular c-partite tournament G with c ≥ 5 contains a (p, |V (G)| − p)-cycle-factor for every 3 ≤ p ≤ |V (G)| − 3.",
  "reason": "Section 1 defines a c-partite tournament as “an orientation of a complete c-partite graph” and a cycle-factor as “two vertex-disjoint cycles of lengths p and q that together cover all vertices”; Proposition 2.6 gives “d+ (v) = d− (v) = (c − 1)r/2”. Here c = 7, r = 1, and {1,2,4} and its negative partition the nonzero residues modulo 7, so there is exactly one arc per pair, both degrees are 3, and p = 3 lies in [3,4]. A directed triangle’s three steps must sum to 7, forcing it to use 1, 2 and 4 once each. Starting with its unique step of 1 gives seven translates each of 0→1→3→0 and 0→1→5→0; the first complement has sink 6 and the second has source 2, so none of the 14 triangles leaves a directed 4-cycle. This refutes Conjecture 1.5 as printed, but the witness is the seven-vertex Paley tournament, Reid’s classical exception for complementary cycles of lengths 3 and n−3, also covered by Volkmann [16], “All regular multipartite tournaments that are cycle complementary”.",
  "check_next": "Check the original formulation in Yeo [23] for a small-order exception before attributing the refuted wording to Yeo. The witness does not refute Theorem 1.7, which begins “There exists a positive integer r0 such that for every c ≥ 4 and r ≥ r0”."
}
