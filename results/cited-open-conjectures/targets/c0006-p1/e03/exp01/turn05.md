REPORT:

**\(R_{\mathrm{ord}}(\mathrm{MC}_7,\mathrm{AP}_5)=26\).** All three anchor-gap cases on 26 vertices were proved UNSAT. This rules out a counterexample at \((7,5)\) and confirms Conjecture 4.13 for this pair only.

| Occupied gaps | Path-length caps, up to permutation | Capacity-feasible anchor triples | Independently checked RUP additions |
|---:|:---:|---:|---:|
| 3 | \((1,1,1)\) | 1,924 | 255,423 |
| 2 | \((2,1,0)\) | 2,574 | 282,415 |
| 1 | \((3,0,0)\) | 2,600 | 247,950 |

All 325 edge colours were selectable; no seed edges were fixed. Minisat22 checked each Glucose4 refutation by reverse unit propagation to a root contradiction. The full instances included 657,800 red-cycle clauses and 65,780 blue-path clauses. For \(a<b<c<d<e\), the blue path tested was \(a,e,b,d,c\), always in the original linear order.

**Why the cases exhaust all colourings.** In an avoiding colouring, the clockwise red neighbours of each vertex split by longest-path rank into at most five blue cliques of size at most four. Thus every blue degree is at least five. The \(\mathrm{AP}_5\)-free edge bound gives at most \(3(26)-6=72\) blue edges, forcing at least twelve vertices of blue degree exactly five. Since \(R_{\mathrm{ord}}(\mathrm{MC}_3,\mathrm{AP}_5)=10\), these vertices contain a red anchor triangle. Its anchors have at least \(23-3\cdot5=8\) common red neighbours, so at least one gap is occupied. The three gap path lengths sum to at most three: otherwise four vertices taken from the gap paths join through the three anchors to form a red \(\mathrm{MC}_7\).

**Lower certificate.** On \([25]\), start with \(ij\) blue exactly when \(0<j-i<4\). Recolour \((3,5),(3,6),(22,25)\) red and \((1,25),(2,6),(3,25)\) blue. Exhaustive enumeration of all 480,700 increasing seven-tuples and 53,130 increasing five-tuples gave exactly **zero red \(\mathrm{MC}_7\)** and **zero blue \(\mathrm{AP}_5\)**.
