REPORT:

**No counterexample: \(g(D(33,q))=g(D(34,q))=38\) for every prime power \(q\ge4\).** The repeated-root hypothesis worked. All four rational words closed under equation (1), and direct constructions covered every characteristic in which all four had bad reduction.

**Rational certificates.** For each \(b\in\{-3,1,2,3\}\), put \(h=b+1\), \(A=(1-Y)^9\), and \(z=Y-1\). Starting with \(c=1\), for \(j=1,\ldots,8\) update
\[
c\leftarrow c+\frac{z^j}{b+2}[z^j]\bigl(1+Yc(bY^9-hc)\bigr),\qquad Y=1+z.
\]
Set \(P=bY^9-hc\). For \(j=19,\ldots,1\), at odd \(j\) take \(w_j=\operatorname{lc}(P)/\operatorname{lc}(A)\) and subtract \(w_jA\) from \(P\); at even \(j\) take \(w_j=\operatorname{lc}(A)/\operatorname{lc}(P)\) and subtract \(w_jYP\) from \(A\). All four peels ended at \((A,P)=(1,0)\).

The full word is \(w_1,\ldots,w_{19}\) followed in the **same order** by \(w_i/h\) for odd \(i\) and \(hw_i\) for even \(i\). For each full word, replay at \(k=34\) returned both endpoints to zero and visited 19 distinct vertices per part. The exact gcd of the four products of absolute reduced letter numerators and denominators was
\[
2^{41}3^{27}5^8 7^{24}.
\]
Thus every characteristic \(p>7\) retains at least one certificate.

**Certificates for the four remaining characteristics:**

| Characteristic | Word construction |
|---|---|
| 2 | Repeat the half \((a,a,a,1+a,1^{15})\) twice, where \(1^{15}\) means fifteen ones. Replay closed identically over \(\mathbb F_2[a]\); choose any \(a\notin\{0,1\}\). |
| 3 | Use the same repeated-root recipe with any \(b\notin\mathbb F_3\). Replay closed identically over \(\mathbb F_3(b)\) at both \(k=33,34\). The only irreducible factors of the reduced letter numerators and denominators were \(b,b-1,b+1\), so every such specialization works. |
| 5 | \(h=2\), half \((3,4,1,3,1,2,1,4,2,3,4,4,4,1,4,2,4,2,1)\). |
| 7 | \(h=1\), half \((5,1,6,3,3,5,6,1,6,3,2,2,3,6,3,2,2,1,3)\). |

The characteristic-5 and -7 halves came from mixed Frobenius orbits of degrees \(2+7\) and \(4+5\), respectively. Both gave exact zero-edge return and 19 distinct vertices per part at both indices.

In each replay, the letters alternately increment \(l_0,r_0\), left first, from the zero edge; equation (1) determines the moving endpoint in increasing coordinate order, with \(l_1=l_2\) set immediately. All specialized increments are nonzero, including across the cyclic join. Dropping coordinate 34 preserves closure and the increments, so each certificate also works at \(k=33\). The paper’s lower bound is 38 at both indices, proving equality here without deciding the general conjecture.
