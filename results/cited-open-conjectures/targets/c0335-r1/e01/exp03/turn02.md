REPORT:

**No counterexample: the complete tree had strictly smaller distance spectral radius in all 105 comparisons.** The diameter filter retained \(1,2,2,5,5\) nonisomorphic seeds at orders \(s=12,14,16,18,20\), respectively. None beat \(C_n\) at \(t=0\) or after any of the six growth rounds.

The smallest absolute gap occurred at \(s=20,t=0\): it lay strictly between \(0.8092\) and \(0.8094\). The core edges were \((0,1),(0,5),(0,8),(1,2),(1,4),(2,3),(5,6),(5,7)\). Attaching leaves until every core vertex has degree three gives the seed. Exact open intervals for this competitor and the complete tree are:

| Growth rounds \(t\) | Order \(n\) | \(\rho(C_n)\) | \(\rho(T_n)\) |
|---:|---:|---:|---:|
| 0 | 20 | \((74.4113,74.4114)\) | \((75.2206,75.2207)\) |
| 6 | 1406 | \((20555.9587,20555.9588)\) | \((20603.5300,20603.5301)\) |

**Certificate.** For each tree, \(Q_{ij}\) was the integer sum of distances from a representative of cell \(i\) to cell \(j\), using singleton seed vertices and one cell per original leaf per new depth. Binary symmetry makes these sums independent of the representative, so a positive Perron vector of \(Q\) lifts to one of the distance matrix. With \(x=Q^{32}\mathbf1\), the exact rational bounds \(\min_i (Qx)_i/x_i\le\rho\le\max_i (Qx)_i/x_i\) separated every pair.

Across **all 90 growth steps**, the relative gap \((\rho(T_n)-\rho(C_n))/\rho(C_n)\) decreased, but the **absolute gap increased**. The competitors came closer only in percentage terms. This rules out the proposed reversal throughout the tested range, not the general conjecture.
