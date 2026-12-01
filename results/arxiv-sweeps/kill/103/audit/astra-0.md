{
  "faithful": true,
  "refutes_paper": true,
  "known": true,
  "plausible_witness": true,
  "verdict": "known",
  "paper_statement": "Conjecture 1.5 (Yeo [23]). Every regular c-partite tournament G with c ≥ 5 contains a (p, |V (G)| − p)-cycle-factor for every 3 ≤ p ≤ |V (G)| − 3.",
  "reason": "Section 1 defines the tournament as “an orientation of a complete c-partite graph” and the factor as “two vertex-disjoint cycles of lengths p and q that together cover all vertices”; Proposition 2.6 gives “Then all partite classes have the same size r” and “d+ (v) = d− (v) = (c − 1)r/2.” The qualifier “for every c ≥ 4 and r ≥ r0” belongs to Theorem 1.7, not Conjecture 1.5. Since S = {1,2,4} and −S partition the nonzero residues modulo 7, the seven singleton classes have exactly one arc per pair, every vertex has both degrees 3, and p = 3 lies in the required interval [3,4]. Translations and multiplication by elements of S can take any arc to 0→1 while preserving arcs; the only vertices completing that arc to a directed triangle are 3 and 5, giving 21·2/3 = 14 triangles. Deleting {0,1,3} leaves 6 a sink, and deleting {0,1,5} leaves 2 a source, so no triangle leaves a directed 4-cycle. This is the seven-vertex Paley tournament, the known exception to Reid’s complementary-cycle theorem discussed by Volkmann [15], “Complementary cycles in regular multipartite tournaments, where one cycle has length four.”",
  "check_next": "To match the historical exception, check that no four vertices induce a transitive tournament: its source would need three transitive outneighbors, but every out-neighborhood is a translate of the cycle 1→2→4→1. Consult Yeo [23] directly before attributing the unqualified wording of Conjecture 1.5 to Yeo’s original formulation."
}
