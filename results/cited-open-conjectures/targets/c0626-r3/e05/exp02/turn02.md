REPORT:

**No counterexample among the 116,424 capacity pairs.** Every 85-term sequence in this family has \(N_9=0\), but every one has a 45-term zero sum at **each** positive/negative split \((9,36),(18,27),(27,18),(36,9)\). The \((9,36)\) split alone supplies at least **2,674,982,912** indexed witnesses per pair.

I computed \(N_{45}\) by matching all row and column margins modulo nine, weighting each selection by the product of its cell binomial coefficients. Equal margins are exactly the zero-sum condition. Summing the row margins forces the positive and negative selection lengths to agree modulo nine, so the four splits exhaust the possibilities.

The exact minimum was **813,140,220,102,179,219**, attained by three pairs. One minimizer, listing allowed cells in lexicographic \((i,j)\) order separately for each orientation, is \(P=(8,6,6,8,8,6)\), \(M=(7,7,7,8,6,8)\). The two-cycle hypothesis is therefore ruled out at the proposed parameters; the unrestricted conjecture remains undecided.
