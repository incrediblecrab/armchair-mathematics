REPORT:
No counterexample was found. The exact computations exclude **every \(K_4\)-free base on at most 11 cells when \(\max_i w_i\le 4\min_i w_i\)**, and every base on at most seven cells with unrestricted positive weights. These exclusions allow edge deletions: they do not assume that adding an edge increases \(s^+\).

The joint edge-and-witness search tested 407 rational PSD witnesses from 102 non-3-colorable seed runs on 10–20 cells. For **all 407**, an exact upper bound on \(L\) ruled out \(9L^2>4n^2H\) for every \(K_4\)-free edge set at those weights. After edge and weight updates, 857 distinct non-3-colorable graph–weight pairs were certified strictly below the threshold. In the unpinned search, balanced complete tripartite graphs attained equality.

The closest non-3-colorable result had \(n=400\) and
\[
0.996103897\le \frac{9s^+}{4n^2}\le 0.996103898.
\]
It also has a short exact certificate independent of the numerical eigensolver. After merging cells with identical neighborhoods, its weights are \((129,1,1,2,129,45,1,91,1)\). The higher-numbered neighbors of cells \(0,\ldots,8\), respectively, are
\[
(34578,\;23458,\;47,\;5678,\;5678,\;6,\;7,\;\varnothing,\;\varnothing),
\]
where each digit denotes one cell. Cells \(0,3,5\) form a triangle, and no four cells span more than five edges. The graph has \(53{,}184\) edges. Deleting the single vertex in cell \(1\) removes 178 edges and leaves three independent classes: \(\{0,2,6\},\{3,4\},\{5,7,8\}\). Interlacing and the three-color bound on the remaining graph give
\[
s^+\le 2(53{,}184)-\frac{2(53{,}184-178)}3
=\frac{213092}{3}
=\frac{4n^2}{9}-\frac{724}{9}.
\]

The evidence favors (3). The proposed mechanism is ruled out in the certified ranges; larger bases with unrestricted weight imbalance remain open.
