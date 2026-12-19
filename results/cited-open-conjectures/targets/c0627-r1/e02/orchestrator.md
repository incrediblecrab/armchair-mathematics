{
  "action": "deepen",
  "reason": "The unbalanced rank-six A×A family has a complete feasibility test. One successful flow can rule out more than the sampled matrix: it identifies a margin pair that every counterexample must block.",
  "hypothesis": {
    "idea": "For A=(000,011,101,110,111) and k=r=6, search for a 5×5 cap matrix M of total 12q−6 with no 6q-term zero sum. Start at q=8 with exactly 14 occupied cells and caps at most 7, then increase support size. If q=8 is exhausted, repeat at q=16.",
    "why": "A selection is a zero sum exactly when its row and column margins each total 6q and are independently congruent modulo q to a scalar multiple of (−1,1,1,1,−2). For any such pair R,C, an integral flow realizes the selection unless some row set I and column set J satisfy R(I) > C(J) + Σ_{i∈I,j∉J} M_ij.",
    "compute": "Use an integer solver for the caps. Whenever a candidate admits a flow with margins R,C, require the next candidate to satisfy at least one of the cut inequalities for that pair. This excludes every matrix admitting those margins without excluding any counterexample. For a surviving matrix, independently enumerate all admissible margin pairs and record a violated cut for each. The explicit matrix and cut table certify that the exact indexed count is zero; solver exhaustion excludes only the searched range."
  }
}
