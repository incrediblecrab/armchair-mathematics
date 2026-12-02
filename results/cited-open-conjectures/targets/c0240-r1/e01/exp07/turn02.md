REPORT:

Neither opposite-satellite construction gives a counterexample. The exact search exhausted both templates over the stated bounds \(n\le241\), \(d\le16\). After the initial size bounds, 1,156 interval-core and 29 coset-core parameter tuples remained. Deduplicating all translated submasks and requiring \(N>2^d\) left only 18 interval-core tuples: 14 with \(k=1\) and four with \(k=2\). None admitted a container.

The decisive obstruction was the self-difference condition. For every nonzero \(g\), both \(T_A-T_A=G\) and \(T_C-T_C=G\) require \(D\cap(D+g)\) to contain a translate of each shape. Thus, with \(u=\min_h|A\cup(C+h)|\), every valid container satisfies
\[
u(n-1)\le\sum_{g\ne0}|D\cap(D+g)|=d(d-1).
\]
All 18 tuples violated this inequality, even at their largest density-compatible \(d\).

For example, \(n=11,\ k=2,\ s=t=4\) gives \(A=\{0,1,4\}\) and \(C=\{0,7,10\}\). The exact count is \(N=67>2^6=64\), but \(u=4\), so a six-point container would require \(40\le30\). The two templates are therefore ruled out; the general conjecture remains undecided by this computation.
