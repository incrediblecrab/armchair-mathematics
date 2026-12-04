{
  "action": "deepen",
  "reason": "Reduce the mixed-block sensitivity-four case to three finite singleton-and-pair searches. The minimum-support ledger gives a different pair-mass threshold for each singleton count, and the case of four singletons can be excluded directly.",
  "direction": "bound",
  "hypothesis": {
    "idea": "Minimize total support for a fixed violating multiset of mass b/D > 16 and load cap D. All blocks are minimal, so none of size greater than one contains a sensitive singleton. Every sensitive singleton must carry D copies: otherwise replacing a larger block by that singleton lowers total support. If a is the number of singleton directions and p is normalized pair mass, the ledger 2b₃+4b₄ ≤ 3Da gives p > 16−5a/2.",
    "why": "At a=0 the ledger leaves only pairs. At a=4, each sensitive pair {i,j} contributes one incidence at each neutral endpoint direction. At x^{i}, each such incidence requires a missing crossing toward one of the four singleton directions to keep sensitivity at most four. Each singleton neighbor can pay for at most three missing crossings, so there are at most six distinct pairs. Total mass is then at most 4+6+6=16. For a=1,2,3, half-integrality of maximum fractional matching forces pair mass at least 14, 23/2, 9 respectively.",
    "compute": "Enumerate inclusion-minimal unit-edge and odd-half-cycle templates reaching each threshold, pinned alongside exactly a sensitive singletons. Test orbit-averaged sensitivity inequalities without assuming symmetric colors, and replay infeasibility certificates in Lean. If a template survives, retain the original pair weights when testing triple extensions: replacing them by a maximum matching preserves the pair threshold, not the residual coordinate loads."
  }
}
