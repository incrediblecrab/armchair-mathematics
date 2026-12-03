REPORT:
**No counterexample.** Using the reductions in the research log, the exact screen excludes cycle ranks 53 and 54, extending the reported exclusion through rank 54. The BFS bound is valid, but at \(A=6\) it cannot improve the star bound before rank 75. Endpoint-degree compatibility, not the BFS improvement, settles rank 54.

With weights \(13/25\) on the component bound and \(12/25\) on \(\Delta\), I enumerated integer profiles satisfying \(\sum(c-2)=2k-2\) and even \(\sum a\). At rank 53 the largest upper bound on \(S-H\) was \(-33/250\). At rank 54 exactly two profiles had positive upper bounds:

| Profile, with entries \((c,b,a)\) | Mixed upper bound on \(S-H\) | Direct-graph test |
|---|---:|---|
| \(1(9,1,9)+11(11,1,11)\) | \(283/26500\) | Impossible: the eleven degree-11 vertices are universal on twelve vertices, forcing the last degree to be 11, not 9. |
| \(2(10,1,10)+10(11,1,11)\) | \(139/13250\) | Necessarily \(K_{12}\) minus one edge. Its endpoint-degree pairs give \(S-H\le-368119/25000\), excluding every allowed tail length. |

For the second profile, the missing edge joins the two vertices of final degree 11. Thus the direct edges have exactly 20 pairs \((11,12)\) and 45 pairs \((12,12)\). As a check from the paper’s definitions, attaching one leaf to each core vertex gives \(n=24\), \(m=77\), radius \(2\), and
\[
R=\frac2{\sqrt{11}}+\frac{10}{\sqrt{12}}+\frac{20}{\sqrt{132}}+\frac{45}{12}.
\]
It is a survivor of the mixed *relaxation*, not a counterexample.

**The BFS threshold is sharp.** A tree path meets each BFS level in at most two vertices. A path vertex therefore has at most five direct neighbors on the path, and a missed vertex has at most six. Counting crossing edges gives \(\sum_v\min(A,(a_v-5)_+)\le(6+A)q\). This bounds the *same* missed vertices as the star, so the component contribution is their maximum, not their sum; protected corridor and tail leaves remain separate.

At \(A=6\), strictly beating the star requires at least 148 units of core excess. Rank 75 attains this threshold: on \(\mathbb Z_{25}\) take steps \(\pm1,\ldots,\pm4\), delete \(0\!-\!4\) and \(0\!-\!21\), and add \(4\!-\!21\). The BFS credit is \(73/12>6\), certifying **seven** missed vertices instead of six. Allowing \(A\) to vary moves the first improvement to rank 53: on \(\mathbb Z_{21}\) take steps \(\pm1,\pm2,\pm3\) and add \(i\!-\!(i+10)\) for \(1\le i\le10\). Here \(A=2\) gives \(41/8>5\).

The hypothesis is useful as a radius screen. The exact results favor \(R\ge\mathrm{rad}-1\), without proving it in general.
