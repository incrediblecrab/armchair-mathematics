REPORT:

**No counterexample was found.** The \(K_6\) hypothesis is ruled out for every \(q=3^n\ge9\). The bridged \(K_5\)–\(K_7\) hypothesis is ruled out at \(q=9\): every allowed capacity vector has a 99-edge zero sum **without using the bridge**. At \(q=27,81\), the bridge search was not exhaustive.

**\(K_6\).** At \(q=9\), a monotone box cover certified all **2,330,713,718,235** labeled capacity vectors in \(\{0,\ldots,8\}^{15}\) of total 76. Each positive box had a lower corner satisfying Tutte’s factor inequalities for some degree profile \(9h\) with \(\sum h_i=10\), hence contained a 45-edge factor. This suffices for every requested power: write \(q=9d\). For any threshold capacity vector \(c\) of total \(10q-5\),
\[
\sum_e\left\lfloor c_e/d\right\rfloor
\ge \left\lceil\frac{90d-5-15(d-1)}d\right\rceil
=75+\lceil10/d\rceil\ge76.
\]
Trim the rounded vector to total 76, take its certified factor, and multiply its edge multiplicities by \(d\). This selects \(5q\) indexed copies within the original capacities, with every degree divisible by \(q\).

**Bridged cliques at \(q=9\).** The internal capacities total 186. The following table gives guaranteed compatible degree-quotient totals; each pair sums to 22, so the factors together select exactly \(9\cdot22/2=99\) copies.

| \(K_5\) capacity total | Guaranteed \(K_5\) quotient total | Minimum \(K_7\) capacity total | Guaranteed \(K_7\) quotient total |
|---:|---:|---:|---:|
| 18–48 | 0 | 138 | 22 |
| 49–56 | 4 | 130 | 18 |
| 57–60 | 6 | 126 | 16 |
| 61–68 | 10 | 118 | 12 |
| 69–80 | 12 | 106 | 10 |

The last row follows by deleting a minimum-degree \(K_7\) vertex: at least \(\lceil5\cdot106/7\rceil=76\) copies remain on a \(K_6\). The direct \(K_7\) computation certified the first four rows except for **one** sorted degree vector at length 130, namely \((37,37,37,37,37,37,38)\). That remaining case has an exact certificate:

Choose a three-vertex set \(U\) with cut capacity at most 74; the average such cut is \(130\cdot4/7=520/7\). Prescribe degrees \(f=18\) on \(U\) and \(f=27\) elsewhere. For disjoint Tutte sets \(S,T\) of sizes \(a,b\), the slack before subtracting the odd-component count is
\[
f(S)+(d-f)(T)-c(S,T)\ \ge\ 18a+10b-8ab.
\]
For \(a+b\le7\), this is at least \(7-a-b\), the maximum possible component count, except at \((0,0)\) and \((3,4)\). At \((0,0)\) the graph is connected (each vertex has at least five neighbors) and \(f(V)=162\) is even. At \((3,4)\) the slack is at least \(54+40-74=20\) if \(S=U\), and at least \(63+40-96=7\) otherwise. Thus every Tutte inequality holds, closing the computational gap.

**Larger bridged instances.** All 749 isomorphism types of 22 saturated internal edges already admitted a bridge-free factor at \(q=9\); those witnesses scale to every \(q=9d\). For arbitrary threshold capacities, all 2,400 sampled instances at each of \(q=27,81\) also admitted a bridge-free factor. Using the bridge was impossible in 743 and 749 of those instances, respectively: the parity constraint did exclude factors, but never the bridge-free solution. This support looks unpromising, though nonsaturated bridged capacities at larger powers remain open, as does the general conjecture.
