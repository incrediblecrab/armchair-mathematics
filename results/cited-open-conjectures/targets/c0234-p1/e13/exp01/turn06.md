REPORT:

**The signed doubling works in every characteristic.** For every prime power \(q\ge4\),
\[
g(D(39,q))=g(D(40,q))=44.
\]
Thus \(n=22\) is ruled out as a source of counterexamples. This does not settle the general conjecture.

**Exact certificate over \(\mathbb F_7\).** The supplied \(m=11\) seed with \(h=b=5\) gives the doubled half
\[
v=(1,1,6,4,1,3,6,5,1,2,6,4,1,5,6,2,1,3,6,4,1,5).
\]
Use \(v\) followed by \(-v\) **in forward order** as alternating left and right color increments from the zero edge. At both \(k=39\) and \(k=40\), replaying (1) returned both endpoints to zero after 44 moves, with **22 distinct vertices in each part** and every cyclic adjacency verified. Independently, the two sides of the second paper’s condition (21), for \(i=1,\ldots,10\), both evaluated to \((3,4,2,6,0,1,0,1,0,5)\).

**Why the test extends to all fields.** Write \(m=2r+1\), \(B_w(z)=zP(z^2)\), and \(C_w(z)=zR(z^2)\). The seed condition is \(P(Y)+hR(Y)=bY^r\). The signed-pair and basis-change identities checked over \(\mathbb Z[X,d]\) give, with \(z=X^2\),
\[
\operatorname{tr}(W_vK)=B_d(z)+C_d(z)
=z\bigl(P(hz^2)+hR(hz^2)\bigr)=h^rbX^{2m}.
\]
Since \(\det(W_vK)=-1\), the full product is exactly
\[
W_{(v,-v)}=(W_vK)^2=I+h^rbX^{2m}W_vK.
\]
For the displayed certificate \(5^5\cdot5=1\bmod7\). In general, identity modulo \(X^{2m}\) gives all the vanishings required by Theorem 3 at \(k=4m-4\). Every increment is nonzero, including at the cyclic join. Projection gives the circuit at \(k=4m-5\), and the paper’s lower bound proves minimality at both indices.

**All-field coverage at \(m=11\) was also checked independently of the seed inventory.** Set \(A=(1-Y)^5,\ h=b+1\), and choose \(\deg c<5,\ c(1)=1\) so that \(1+Yc(bY^5-hc)\equiv0\pmod A\). Peel \((A,bY^5-hc)\) as in the log. The rational inputs \(b=-3,3\) both closed under (1); the gcd of their products of absolute reduced numerators and denominators, including \(b,h\), was \(2^{10}3^2 7^4\). Thus at least one certificate survives in every characteristic except \(2,3,7\).

- In characteristic \(2\), the half \((T,T,T,T+1,1^7)\), where \(1^7\) denotes seven ones, works with \(h=1\) for every \(T\ne0,1\). Its doubled trace coefficient is \(T^3(T+1)\).
- In characteristic \(3\), the same peel with \(b=T\) excludes at most 51 roots, so it covers every \(q\ge81\). It also worked over \(\mathbb F_{27}\) at a root of \(T^3+T^2+T+2\). Over \(\mathbb F_9\), use \(w=(1,1,3,6,2,3,5,8,1,6,7)\), \(h=5\), encoding \(a+bT\) by \(a+3b\) with \(T^2=-1\). Both small-field replays gave 22 distinct vertices per part at both indices.
- In characteristic \(7\), the displayed certificate works over the prime field and hence every extension.

The same identity transports the logged all-field odd seeds \(m=13,15,17,19,21\) to girths \(52,60,68,76,84\), respectively, at \(k=4m-5,4m-4\). Direct equation-(1) replays passed at both indices for an explicit input at each of those five lengths.
