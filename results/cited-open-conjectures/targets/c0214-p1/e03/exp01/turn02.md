REPORT:

The ordered-column calculation verifies the claimed beta kernel **for every admissible width**. Both endpoint terms are present after differentiation; each vanishes for a specific degree reason, not by antisymmetry. The even and odd cofactor signs then give the same strictly positive lower bound. **No counterexample was found; this test supports the conjecture.**

**Kernel calculation.** Write \(r=m-1\), \(X=1-x\), \(Y=1-y\), \(D=1-XY\), \(L_x=-\log X\), \(L_y=-\log Y\), and \(d=p+1-i\). Differentiating the closed ordered-pair sum at \(N=r\), before extracting either row, gives exactly
\[
Q'_{1i}(r)=[x^W y^{b_i}]X^pY^d
\left((x-y)\frac{L_x+L_y}{D}-Y^rL_x+X^rL_y\right).
\]
The first endpoint term vanishes because \(d+r=e-i<b_i\); the second vanishes because \(p+r=e-1<W\).

For the surviving term, use \((L_x+L_y)/D=\int_0^1(1-aD)^{-1}\,da\). Setting \(k=aY/(1-ay)\) gives \(1-aD=(1-ay)(1-kx)\), and hence
\[
[x^W]\frac{X^p(x-y)}{1-kx}
=(-1)^p k^{W-p-1}(1-k)^p(1-yk).
\]
The substitution \(s=1-k=(1-a)/(1-ay)\) now yields, with \(d\rho=s^p(1-s)^{W-p-1}ds\),
\[
(-1)^pQ'_{1i}(r)=
\int_0^1[y^{b_i}](1-y)^d\frac{1-(1-s)y}{1-sy}\,d\rho.
\]
Likewise \((-1)^pF'_1(r)=(-1)^p[x^W]X^pL_x=\int_0^1d\rho\). Neither calculation uses forward differences.

**Cofactor signs and bound.** Order the \(r\) old free columns by decreasing \(z\). In the \(Q'\) term, moving the first-row vector past the \(p\) fixed columns contributes \((-1)^p\). If old column \(j\) is omitted, moving its replacement into position contributes \((-1)^{j-1}\), for **both** parities of \(m\). Thus the cofactor row applied to the unit triangular pivot matrix is \((0^p,1,-1,1,\ldots)\). For odd \(m\) there is also an \(F'\) term: its sign is \((-1)^{p+r}=(-1)^p\) because \(r\) is even.

With the profiles \(g_i\) from the research log, write \(G_i=g_i(b_i)\). Back-substitution gives \(h_i=(-1)^{i-p-2}G_i\). In the upper rows this sign times the kernel sign \((-1)^d\) is always \(-1\), giving the subtraction of \(B\). In the lower rows, reversing the profile sums gives the polynomial \(A=\sum_{x=1}^{b}g_{p+2}(x)s^{x-1}\), where \(b=b_{p+2}\). The constant contribution can be checked by extending the reversed recurrence to \(x=0\): \(g_i(0)=1-g_{i+1}(0)\), starting from \(g_{e+1}(0)=0\). The lower rows therefore contribute \(r\bmod2\); the \(F'\) term contributes \(m\bmod2\). Their sum is **one**, not a parity-dependent sign.

Consequently the integrand is \(H=1+(2s-1)(A-B)\). At upper stage \(d\), each active weight splits by the exact identity
\[
s^{x-1-d}(1-s)^d
=s^{b_i-1-d}(1-s)^d+
\sum_{y=x+1}^{b_i}s^{y-2-d}(1-s)^{d+1}.
\]
The endpoint has multiplicity \(G_i\), exactly the term removed in \(B\); all remaining weights are nonnegative. Thus \(0\le A-B\le A\). Since \(g_{p+2}(x)\le 2^{x-1}\), the finite geometric sum gives \(H\ge(2s)^b\) for \(s\le1/2\), while \(H\ge1\) for \(s\ge1/2\). This recovers
\[
[t]\lvert\mathrm{ShPP}_{\lambda/\mu}(t-1)\rvert
\ge \int_{1/2}^1 d\rho
\ge \frac{1}{2^W(W-p)}>0
\]
for the connected \(m\ge2\) shapes under test.

**Exact checks.** All **10,556** admissible row-coefficient comparisons through \(W=14\) agreed. On all **441** connected, no-empty-row pairs with \(W\le6\) and \(m\ge2\), the signed wedge, profile integral, and independent strict-chain calculation agreed. For example, for \((4,3,2,1)/(2)\), the odd case, the cofactor row is \((-2,2,-1)\). The numbers of strict chains from \(\mu\) to \(\lambda\) with \(j=1,\ldots,8\) steps are \((1,12,56,136,189,152,66,12)\), giving \(\sum_j(-1)^{j-1}c_j/j=13/210>1/48\). For the even case \((3,2,1)/(2)\), the counts are \((1,4,5,2)\), giving \(1/6>1/16\).
