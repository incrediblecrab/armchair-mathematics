REPORT:

No counterexample was found. Across **32 distinct realized intersection arrays**, all 48 eligible interior indices \(d/2<i\le d-2\) had **both** \(D(i,d-1)<0\) and \(D(i,d)<0\). Thus every tested interior score lost strictly to *each* endpoint. Distance \(d\) won on 30 arrays and \(d-1\) on two.

For the three priority graphs, **only the original adjacency** \(S=\{1\}\) survived as a connected distance-regular graph of diameter at least five:

| Parent | Nonempty distance sets tested | \(\theta_1\) | Winning distance |
|---|---:|---:|---:|
| Biggs–Smith | 127 | \((1+\sqrt{17})/2\) | 7 |
| Foster | 255 | \(\sqrt6\) | 8 |
| Ivanov–Ivanov–Faradžev | 255 | \(5\) | 8 |

The full scan tested **9,792** pairs \((\text{parent array},S)\): 242 unions were disconnected, 9,474 had diameter below five, 22 failed layer-neighbor constancy, and 54 survived, giving the 32 arrays after deduplication. Additional coverage comprised the dodecahedron, Tutte 12-cage and its line graph; bipartite doubles of Petersen, Clebsch, Hoffman–Singleton, Gewirtz, \(M_{22}\), and Higman–Sims; shortened binary and ternary Golay coset graphs and the punctured-shortened binary case; \(H(n,2)\) for \(5\le n\le12\), \(H(5,3)\), \(H(6,3)\), and the binary unions \(S=\{1,2\},\{1,n\}\) for \(9\le n\le12\). Signs were computed by isolating the second-largest root of each layer characteristic polynomial and evaluating the cosine recurrence exactly.

**Closest simultaneous miss:** the order-23 Golay parity double at \(i=5\), under both the raw margin \(\min(D(i,d-1),D(i,d))\) and the score ratio to the winning endpoint. Its array is \(\{23,22,21,20,3,2,1;1,2,3,20,21,22,23\}\). At \(\theta_1=9\), the cosines are \((253,99,29,3,-3,-29,-99,-253)/253\), giving
\[
D(5,6)=-1352/253,\qquad D(5,7)=-1168/253,\qquad
\frac{R_5}{\max(R_6,R_7)}=\frac{1100}{1269}<1.
\]
The two \(d-1\) winners were the length-23 and length-22 binary Golay cases. They confirm that \(d-1\) matters, but neither threatens the endpoint conjecture. The sporadic-union hypothesis is ruled out for the tested arrays, not in general.
