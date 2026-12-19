REPORT:

No counterexample at \(q=4,n=17\). The exhaustive search found **110 rotation-and-scaling orbits** of valid weights. An explicit circuit gives \(g(D(30,4))=g(D(29,4))=34\). The proposed odd-\(n\) equivalence also holds in both directions, so a zero count in a future exhaustive search would be decisive.

**Certificate.** Write \(\mathbb F_4=\{0,1,2,3\}\), with \(2=\omega\), \(3=\omega+1\), and \(\omega^2=\omega+1\). Take the 17 cyclic weights consisting of thirteen \(1\)'s followed by \(2,1,3,1\). Their matching sums are \((\mu_0,\ldots,\mu_8)=(1,0,0,0,0,0,0,0,0)\). Starting at the all-zero edge, use the following 17-increment block **twice**, alternating left and right color changes continuously:
\[
(\underbrace{1,\ldots,1}_{14},3,2,1).
\]
Solving (1) after each change returned both endpoints to zero and gave exactly 17 distinct vertices on each side, at both \(k=30\) and \(k=29\). This certifies a 34-cycle directly from (1); the paper's lower bound gives equality.

| \(n\) | Tested with \(c_n=1\) | Hits with \(c_n=1\) | Labeled weight hits | Rotation-and-scaling orbits |
|---:|---:|---:|---:|---:|
| 11 | 59,049 | 154 | 462 | 14 |
| 13 | 531,441 | 286 | 858 | 22 |
| 17 | 43,046,721 | 1,870 | 5,610 | 110 |

The supplied joins at \(n=11,13\) gave weights `12231111112` and `3123123111112`, respectively; both appeared after normalization. For enumeration, the path polynomial on vertices \(i,\ldots,j\) used \(P_{i,j}=zP_{i,j-1}+c_{j-1}P_{i,j-2}\), with empty and singleton values \(1,z\). The test was \(P_{1,n}+c_nP_{2,n-1}=z^n\), splitting on use of the wrap edge. Every reported orbit representative also closed under (1).

**Why the test is exact.** For odd \(n\ge3\), \(k=2n-4\), the stated matrix encoding records both colors and at least one endpoint coordinate at every index; (1) recovers the rest in increasing order. Under a left increment \(u\), (1) adds \(ux\) times the first column to the second modulo \(x^n\); a right increment \(v\) adds \(vx\) times the second to the first. Since the constant matrix is \(I\), closure is equivalent to the shear product being \(I\bmod x^n\), independently of the starting edge.

Let \(A\) be the first \(n\) shears, starting upper, and \(B\) the inverse of the remaining product. Their only degree-\(n\) terms are \(s x^n\) in \(A_{12}\) and \(t x^n\) in \(B_{21}\), with \(s,t\ne0\). Closure gives \(A=B\bmod x^n\). Thus their diagonals agree exactly, \(B_{12}=A_{12}-sx^n\), and \(B_{21}=A_{21}+tx^n\). Equating determinants gives
\[
A_{12}-\lambda A_{21}=sx^n,\qquad \lambda=s/t.
\]
For first-half increments \(w_1,\ldots,w_n\), \(s=\prod_i w_i\). The path recurrence gives \(A_{12}/s=P_{1,n}(x)\) and \(A_{21}/s=P_{2,n-1}(x)/(w_1w_n)\) with \(c_i=1/(w_iw_{i+1})\) for \(i<n\). Taking \(c_n=-\lambda/(w_nw_1)\) therefore gives exactly \(Q_c(x)=x^n\).

Conversely, from any such nonzero weights set \(w_1=1\), \(w_{i+1}=1/(c_iw_i)\), and \(h=1/(c_nw_nw_1)\). Use \(hw_1,w_2/h,hw_3,\ldots,hw_n\) as the second half. Its inverse product has the same diagonals as \(A\) and off-diagonals \(-A_{21}/h,-hA_{12}\). The matching identity gives \(A_{12}+A_{21}/h=sx^n\), so the halves close modulo \(x^n\). Every increment is nonzero, including at the cyclic join. Thus the hypothesis is an exact criterion, but all three tested lengths support the girth conjecture rather than refute it.
