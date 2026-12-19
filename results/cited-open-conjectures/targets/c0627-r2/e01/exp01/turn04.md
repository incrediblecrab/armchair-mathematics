REPORT:
No counterexample. With cell multiplicities at most \(q-1\), the twisted \(3\times4\) grid is ruled out for **every dyadic \(q\)**, and the punctured \(4\times4\) comparison is ruled out for **every \(q\ge3\)**. At \(q=2\), neither grid can reach the conjectured threshold under the cap.

**Twisted grid (\(k=r=5\)).** For \(q\ge8\), put \(h=q/4\) and \(U_{ij}=\lfloor m_{ij}/h\rfloor\). The search found an integral table \(Z\le U\) of sum 20 with every margin divisible by 4. Thus \(x=hZ\) selects exactly \(5q\) terms: its margins are divisible by \(q\), and its cell counts are even, so **the same selection works for every twist**.

At length \(10q-5\), the maximum coarse deficit \(\sum(3-U_{ij})\) is 4 for \(q=8\), 6 for \(q=16\), and 7 for \(q\ge32\). Integral transportation cuts certified all **1,353**, **11,440**, and **27,456** labeled tables at those respective deficits, with zero misses. Smaller deficits only increase capacities. At \(q=4\), taking \(E\) to be the two full rows avoiding the deficient cell gave all 32 syndromes, each with at least 11,664 indexed witnesses of length 20.

**Punctured grid (\(k=r=6\)).** With \(U_{ij}=\lfloor4m_{ij}/q\rfloor\), all **2,784,600** labeled tables of active-cell deficit 11 admitted a table \(Z\le U\) of sum 24 with margins divisible by 4. This covers smaller deficits too. Scaling \(Z\) by \(q/4\) gives a feasible flow below \(m\) with integral margins divisible by \(q\); transportation integrality gives an actual \(6q\)-term selection.

For deficit at least 12, the raw deficit budget \(3q-9\) forces every active \(U_{ij}\ge2\): a deficit-12 pattern containing a cell deficit of at least 2 exceeds the budget by at least \(1,9,6,4\) for \(q=3,4,5,6\), respectively, and these gaps repeat modulo 4. A single witness then suffices: put zeros on a \(2\times2\) block containing the puncture and twos elsewhere. Both margin lists are \((4,4,8,8)\), up to permutation.

This eliminates the proposed capped-grid route, not Conjecture 1.1 in general.
