{
  "action": "deepen",
  "reason": "The suggested C₃⁸ target cannot fail: D(C₃⁸⊕C₉)=25, so lifting each term to (g,1) finds a zero-sum of length 9 or 18 among any 25 terms. If it finds 9, remove those terms from the original 34 and repeat on the remaining 25. Either outcome gives 18. Instead test C₃⁷, where D=15 and a 29-term sequence avoiding length 15 would refute the conjecture at k=5.",
  "hypothesis": {
    "idea": "Search for a ternary [14,7] linear code with no word of digit sum 14 or 15, using representatives 0,1,2. Its parity-check columns, each taken twice, together with one zero give an explicit counterexample.",
    "why": "This tests every 29-term sequence containing 14 disjoint equal pairs, not just pairs arranged into two bases. Translate the unpaired term to zero; translation preserves all 15-term sums. A selection then uses each pair 0, 1, or 2 times. Its multiplicity vector must lie in the parity-check kernel and have digit sum 14 if the singleton is used, or 15 otherwise. A rank-deficient check matrix need not be searched separately: its kernel contains a 7-dimensional subcode inheriting avoidance.",
    "compute": "First test feasibility of the integral complete weight-enumerator MacWilliams constraints, setting A(a,b)=0 whenever a+2b is 14 or 15, where a,b count ones and twos. Infeasibility closes the family; feasibility alone proves nothing. If feasible, search systematic checks [I|M] with arbitrary 7×7 ternary M, imposing W(y)+W(−My)∉{14,15} for all 2,187 vectors y. Do not quotient by independent column sign changes: they alter digit sums. For any surviving M, report its columns and verify F(15,0)=0 by the full indexed recurrence."
  }
}
