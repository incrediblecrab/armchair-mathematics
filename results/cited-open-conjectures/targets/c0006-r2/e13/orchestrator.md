{
  "action": "deepen",
  "reason": "At (7,5), the 25-vertex witness makes an unrestricted search on 26 decisive: SAT refutes the conjecture, while UNSAT proves equality for this pair. There is an exact row-threshold encoding that does not freeze any edge of the witness.",
  "hypothesis": {
    "idea": "Search for a 26-vertex avoider using one threshold p_b per vertex b. In each column j, order the blue predecessors of j. If b is not the last blue predecessor, require p_b ≤ j; if b is not the first, require j ≤ p_b.",
    "why": "These inequalities are feasible exactly when there is no blue AP₅. A conflict at b gives columns d<e with a larger blue predecessor c at d and a smaller blue predecessor a at e. Then a<b<c<d<e and a–e–b–d–c is blue. Conversely, every blue AP₅ gives precisely that conflict.",
    "compute": "Combine the thresholds with red MC₇ exclusion. The peeling bound gives at most 72 blue edges, and every vertex has blue degree at least 5: its red neighbours in cyclic order after it split into five blue path-rank classes of size at most four. Thus at least 12 vertices have blue degree exactly 5. Branch on the first such vertex (positions 1–15); its 20 red neighbours must fill five blue four-cliques. Keep the original order for all blue constraints. On SAT, print the colouring and independently enumerate all 657800 seven-sets and 65780 five-sets. On UNSAT, retain checked proofs covering all 15 branches."
  }
}
