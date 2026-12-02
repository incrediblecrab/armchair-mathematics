REPORT:

**The capacitated \(K_6\) hypothesis is ruled out for every \(q=3^n\), \(n\ge2\).** Every profile in the proposed family contains an indexed zero-sum subsequence of length \(5q\). This does not settle Conjecture 1.1 outside the family.

At \(q=9\), the exhaustive computation showed that **length 76 already suffices**, below the conjectured threshold of 85. The search partitioned the capacity profiles into 25,506 cells up to vertex relabeling, using the three capacity ranges \(0\!-\!2,\ 3\!-\!5,\ 6\!-\!8\) on each edge. Of these, 5,757 required further checking. Using 462,288 initial factors and 40 additional factor orbits, the SAT search ruled out every remaining profile of length at least 76. Each exclusion came from an integer vector \(x\) checked to satisfy \(\sum_e x_e=45\) and to have all six vertex degrees divisible by 9; it excluded only profiles with enough copies of every edge to realize \(x\).

The base bound is not claimed sharp. The largest factor-free **two-level** profile had length 72: take eight copies of each edge of \(K_{2,4}\) and eight copies of the edge joining the two vertices on the smaller side. Each vertex on the four-vertex side has available degree 16, so its selected degree in a zero sum of length 45 could be at most 9 (the sixth degree is also divisible by 9 since the total degree is 90). Thus at most \(4\cdot9+8=44\) edges could be selected.

For the lift, write \(q=9t\) and set \(c_e=\lfloor m_e/t\rfloor\). Then \(c_e\le8\), and rounding down on 15 edges gives
\[
\sum_e c_e\ge \left\lceil\frac{90t-5-15(t-1)}t\right\rceil
=75+\left\lceil\frac{10}{t}\right\rceil\ge76.
\]
The base computation supplies a factor \(x\le c\). Selecting \(t x_e\le m_e\) distinct copies of each edge gives exactly \(45t=5q\) terms, with every vertex degree divisible by \(9t=q\). Hence the indexed count is positive for every proposed profile; none is a counterexample.
