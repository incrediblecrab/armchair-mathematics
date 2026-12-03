REPORT:

**No counterexample was found.** The starting-edge reduction is valid: an alternating increment word closes at one edge if and only if it closes at every edge. The two half-walk endpoint sets intersected in every case below.

| Field | Half-lengths \(n\) with directly replayed length-\(2n\) circuits in \(D(2n-4,q)\) | Consecutive range including the paper’s lifting result |
|---|---|---|
| \(\mathbb F_4\) | Every \(10\le n\le69\), plus \(71,72\) and further cases | \(10\le n\le72\); \(70=2\cdot35\) lifts |
| \(\mathbb F_5\) | Every \(10\le n\le64\), plus \(66\) and further cases | \(10\le n\le66\); \(65=5\cdot13\) lifts |

Each successful replay checked equation (1), return to the zero edge, and exactly \(2n\) distinct vertices. With projection to the adjacent odd dimension and the paper’s lower bound, this gives **\(g(D(k,4))=g_k\) for \(15\le k\le140\)** and **\(g(D(k,5))=g_k\) for \(15\le k\le128\)**. No unsuccessful larger search exhausted both endpoint sets.

**Why the zero-edge test is exact.** Write the proposed matrix as \(M=\left(\begin{smallmatrix}A&B\\C&D\end{smallmatrix}\right)\), substitute \(t=X^2\), and use
\[
\widehat M=\begin{pmatrix}A&XB\\ C/X&D\end{pmatrix}\pmod{X^n}.
\]
For \(k=2n-4\), this uniform cutoff retains exactly the prescribed coefficients. If \(n\) is even, the last retained degrees are \(n-2\) on the diagonal and \(n-1\) off it; if \(n\) is odd, they are \(n-1\) and \(n-2\), respectively. Equation (1) recovers the remaining edge coordinates. Subtracting (1) before and after a color change gives right multiplication by an upper shear with entry \(uX\) or a lower shear with entry \(vX\). Since \(\widehat M(0)=I\), cancellation modulo \(X^n\) proves starting-edge independence. The shear updates also agreed with direct coordinate updates in 528 comparisons over \(\mathbb F_4\) and 704 over \(\mathbb F_5\).

**Rebuildable certificates.** At \(n=10,\ k=16\), start at the zero edge and alternate left and right color increments. Over \(\mathbb F_4\), use `1111111213` twice, with \(2=\alpha,\ 3=\alpha+1,\ \alpha^2=\alpha+1\). Over \(\mathbb F_5\), use `1111122112` followed by its termwise negative. Both replays returned to zero with 20 distinct vertices.

The search also yields an **infinite positive family** in characteristic two. Let \(r,s\) be powers of two, \(n=r+s\ge3\), and choose nonzero \(a,b\) with \(a+b=1\). Take the half-word \(w=(a,1^{r-1},b,1^{s-1})\), where exponents denote repetitions. The circuit word is \(ww\). Direct \(\mathbb F_4\) replays with \((a,b)=(2,3)\) gave respectively **258, 520, 1056, and 2050 distinct vertices** for \((r,s)=(1,128),(4,256),(16,512),(1,1024)\).

For an exact family certificate, put \(S(d)=\left(\begin{smallmatrix}dX&1\\1&0\end{smallmatrix}\right)\), \(S=S(1)\), and \(P=\prod_i S(w_i)\). Expanding at the two marked digits and using \(X(S^{j-1})_{11}=\operatorname{tr}(S^j)\) in characteristic two gives
\[
\operatorname{tr}P
=(1+a+b)\operatorname{tr}(S^n)
 +(a-1)(b-1)\operatorname{tr}(S^r)\operatorname{tr}(S^s)
=abX^n.
\]
The last equality uses Frobenius. With \(J\) the coordinate-swap matrix, the left-start word \(w\) and right-start word \(\operatorname{rev}(w)\) have matrices \(PJ^n\) and \(JP^\mathsf TJ\,J^n\). Their difference is \((\operatorname{tr}P)J^n=0\bmod X^n\). Thus the endpoints match; reversing the second walk gives \(ww\), with no backtrack at either join.

The evidence favors the conjecture. The intersection test could certify a counterexample, but **no disjointness certificate was obtained**.
