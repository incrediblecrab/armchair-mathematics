REPORT:
**Downward failure at \((7,5)\) is ruled out.** The unrestricted last-vertex encoding is SAT. Its reconstructed 25-vertex colouring has **0 red \(\mathrm{MC}_7\)** among 480,700 increasing seven-tuples and **0 blue \(\mathrm{AP}_5\)** among 53,130 increasing five-tuples. Thus \(R_{\mathrm{ord}}(\mathrm{MC}_7,\mathrm{AP}_5)\ge 26\), consistent with the conjectured value 26 but not proving equality.

**Rebuild the witness.** Partition vertices \(1,\ldots,24\) into consecutive blocks of sizes \(2,4,4,4,4,4,2\). Colour all within-block edges blue. For each \(s\in\{1,6,10,14,18\}\), colour the edges from \(s\) to the first three vertices of the next block blue. Also colour all four edges from \(\{1,2\}\) to \(\{23,24\}\) blue. Every other prefix edge is red. Give vertex 25 exactly the following red neighbours, colouring its other edges blue:
\[
\{1,3,4,6,7,8,10,11,12,14,15,16,18,19,20\}.
\]

The prefix had 17 distinct endpoint pairs of increasing red six-vertex paths. Of all 25 branches, only **least blue neighbour \(a=2\)** was feasible for this prefix. The counts above were checked directly on the completed colouring: for each increasing tuple, the red test used traversal \(1,2,3,4,5,6,7,1\), and the blue test used \(1,5,2,4,3\).
