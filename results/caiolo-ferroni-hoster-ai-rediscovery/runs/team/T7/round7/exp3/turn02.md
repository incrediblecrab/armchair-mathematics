REPORT:

**No counterexample. Every single-row gain lift of the 3-by-3 vertex grid with the distinguished column \(p\), over every field, has eight distinct negative dual Chow zeros.** This rules out H3, not Conjecture 7.3 in general.

I enumerated the flats of the 13 cycle-sum normals. Their nonzero minors have absolute values \(1,2,3\), so only characteristics 2 and 3 can differ from characteristic zero. The enumeration gave 88 labelled balance patterns in characteristic zero or \(>3\), 64 in characteristic 2, and 85 in characteristic 3. Their union has **97 patterns**, including those requiring field extensions. Ranking all 8,192 edge-and-\(p\) subsets per pattern and applying Propositions 4.6–4.7 gave **25 distinct full polynomials**.

For the characteristic-three seed with all face gains equal to 1, exactly the four L-shaped boundaries are balanced. This pattern occurs in no other characteristic. Its exact coefficients, in ascending degree, are
\[
\begin{aligned}
H^* &: (184,57078,1288934,6831644,11609251,6831644,1288934,57078,184),\\
G &: (184,55606,950146,2186666,410043).
\end{aligned}
\]

**Exact root certificate.** For all 97 patterns, \(G\) and its square-free part both had degree four, with Sturm variations \((4,0)\) at \((-\infty,0)\). The same rational cuts also isolate the roots in every case:
\[
(-5,-1),\qquad (-1,-1/3),\qquad (-1/3,-1/16),\qquad (-1/16,0).
\]
Indeed, across the family, \(\min G(-5)=3963619\), \(\max G(-1)=-358169\), \(\min 3^4G(-1/3)=323257\), \(\max 16^4G(-1/16)=-2335919\), and \(\min G(0)=79\). Each negative root of \(G\) gives two distinct negative reciprocal roots of \(H^*(x)=(1+x)^8G(x/(1+x)^2)\). Thus even the characteristic-specific balance conditions preserve a common separation of all four gamma roots.
