REPORT:
**No counterexample: all 7,322 pairwise-spanning triples, in 61 automorphism orbits, fail nefness before volume is tested.** In every orbit, the interval constraints force the three chosen heights to sum to at most **6**, not the required **9**. This obstruction holds even for real heights.

The exact certificate is a flat \(A\). For each chosen \(R_i\), set \(G_i=\operatorname{cl}(A\cup R_i)\). In every orbit there is an \(A\) such that \(\operatorname{rk}(A\cap R_i)\le2\) and \(G_i\cap G_j=A\) for \(i\ne j\). Packing \(A\) and \(R_i\) on \([A\cap R_i,G_i]\) gives
\[
z(G_i)-z(A)\ \ge\ z(R_i)-z(A\cap R_i)=3.
\]
But the three sets \(G_i\setminus A\) are disjoint, so packing them on \([A,E]\) gives
\[
9\ \le\ \sum_i\bigl(z(G_i)-z(A)\bigr)\ \le\ 6-z(A)\ \le\ 6.
\]
For example, for \(R_i=123,145,246\), take \(A=124\). The three closures are \(1234,1245,1246\): the interval requires mass at least three on **each** of \(3,5,6\), from a total of at most six.

To reproduce the enumeration, label the Fano points \(1,\ldots,7\) with lines \(\{i,j,i\mathbin{\mathrm{xor}}j\}\), freely add \(8\), and dualize. Enumerate unordered triples of rank-three flats with pairwise join \(E\), quotient by \(\mathrm{GL}(3,2)\) fixing \(8\), and scan flats \(A\) in increasing rank for the two conditions above. The minimum anchor ranks \(1,2,3\) cover respectively **12, 13, 36 orbits** (896, 1,932, 4,494 labeled triples). Independently, the relaxation using all 1,326 strict intervals had exact primal and dual optimum **6** for the chosen-height sum in every orbit when the chosen heights were capped at three rather than fixed.

Thus raising other heights cannot repair this seed. The hypothesis is ruled out by nefness, not by loss of bigness; the general conjecture remains open.
