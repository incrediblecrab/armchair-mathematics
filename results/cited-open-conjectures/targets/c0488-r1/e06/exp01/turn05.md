REPORT:

**No counterexample exists for \((d,m)=(3,4)\) under the stated linkage reduction.** The exact enumeration left 1,716 numerical residual Hilbert vectors. For every \(t\), the minimum surviving length was exactly \(81-H'_{1+t}(3,4)\), and a grid construction attained it. In particular, **\(u_{10}(3,4)=39\)**. This does not settle the conjecture for other \((d,m)\).

**Length-35 control.** The depth-three filter independently reproduced all seven rows, each of the form \(a=(1,4,a_2,a_3,a_4,a_5,0,0,0)\). The split counts reproduced the research log with one bookkeeping clarification: the reported first count of 10 uses the quotient bounds \(c,g\le a\). Testing \(g\le b\) alone gives 15 for that row.

| \((a_2,a_3,a_4,a_5)\) | \(g\le b\), with \(c,g\le a\) | Also \(c\le e\) |
|---|---:|---:|
| \((7,9,9,5)\) | 10 | 2 |
| \((10,7,7,6)\) | 0 | 0 |
| \((10,7,8,5)\) | 0 | 0 |
| \((10,8,6,6)\) | 0 | 0 |
| \((10,8,7,5)\) | 7 | 0 |
| \((10,9,6,5)\) | 0 | 0 |
| \((10,10,5,5)\) | 1 | 0 |

**All-length computation.** For \(t=0,\ldots,31\), the independently computed minima, in order, were
\[
\begin{split}
&0,18,24,26,27,36,42,44,45,48,50,51,52,53,54,60,\\
&62,63,66,68,69,70,71,72,74,75,76,77,78,79,80,81.
\end{split}
\]
The decisive step was to reapply the two-factor tests to the linked vectors **and to the smaller complete-intersection types used in each split**, until no set changed. For types with \(v\le4\) variables and \(q\le2\) quadrics, the sieve used the coefficient bounds from \((1+z)^q(1+z+z^2)^{v-q}\), Macaulay growth with the paper’s strictness condition, linkage, and reduction to essential variables. For a forced product \(LM\) or \(LQ\), it required compatible quotient and colon vectors in both factor orders. For a space of at least two quadrics, it allowed either a coprime pair or a common linear factor. These are necessary conditions, so rejecting every vector below a threshold excludes realizations without assuming that every survivor is realizable. At **length 41 with \(t\ge6\)**, the essential-variable and linkage tests left 12 vectors; the iterated two-factor tests left **zero**. No generic-rank assumption was needed.

**Sharpness at \(r=10\).** Over \(\overline{\mathbb Q}\), in coordinates \([u:x_1:x_2:x_3:x_4]\), take the four cubics \(x_i(x_i-u)(x_i-2u)\). Set \(P=x_1(x_1-u)\) and adjoin
\[
Pu,\quad Px_2,\quad Px_3,\quad Px_4,\quad
x_1x_2(x_2-u),\quad x_1x_2x_3.
\]
Their coefficient rank is 10. The first four exclude infinity and restrict \(u=1\) to the ternary grid. The retained slices are \(x_1=0\) (27 points), \((x_1,x_2)=(1,0)\) (9), and \((x_1,x_2,x_3)=(1,1,0)\) (3). The exact cubic evaluation rank on these 39 points is 25. The paper’s seventh lex tuple is \((1,1,1,0,0)\), giving \(H'_7=27+9+3=39\). Thus the explicit system attains the prediction, while the length-41 exclusion rules out even one additional point.
