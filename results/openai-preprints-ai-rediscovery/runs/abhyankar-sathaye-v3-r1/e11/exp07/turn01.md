REPORT:

Every \(F=x^3y+y^2z+z^2+G\) with \(\deg_{(1,1,2)}G<4\) **fails the polynomial-quotient hypothesis over \(\mathbb C\)**. The obstruction holds over every finite extension in every characteristic \(p\equiv1\pmod3\). This excludes the family; it does not prove `answer_P` or `answer_notP`.

**One coefficient test for both counts and power sums.** Let \(k=\mathbb F_q\), \(h=q-1\), \(M_j=\sum_{x\in k^n}H(x)^j\), and \(N(c)=\#\{x:H(x)=c\}\). In \(k\),
\[
M_j=(-1)^n\sum_{d_1,\ldots,d_n\ge1}
 [x_1^{hd_1}\cdots x_n^{hd_n}]H^j,\qquad
N(c)=-\sum_{j=0}^{h}c^{h-j}M_j.
\]
The first formula follows by summing each monomial: \(\sum_{a\in k}a^e\) is \(-1\) for positive multiples of \(h\), and zero otherwise, including \(e=0\). For the second, sum the indicator \(1-(H-c)^h\) and use \((T-c)^h=(T^q-c^q)/(T-c)=\sum_{j=0}^h c^{h-j}T^j\).

For positive weights of sum \(W\) and \(D=\deg_w H>0\), this gives \(M_j=0\) when \(Dj<Wh\). At equality only the exponent \((h,\ldots,h)\) contributes. Its coefficient has an **extension-persistence rule**: if \(s_1=W(p-1)/D\) is integral, put
\[
s_r=W(p^r-1)/D,\qquad a_r=[x^{(p^r-1)\mathbf1}]H^{s_r}.
\]
Then \(a_r=a_1^{1+p+\cdots+p^{r-1}}\). Indeed, in \(H^{s_r}=H^{s_1}(H^{s_{r-1}})^p\), the exponent supplied by the first factor must be \(p-1\bmod p\) in every variable. Its weight is at most \(Ds_1=W(p-1)\), so every component is exactly \(p-1\). This gives \(a_r=a_1a_{r-1}^p\).

**Application to the specified face.** Here \(D=W=4\), so \(N(c)=a_r\) in \(k\) for *every* \(c\), with positive sign since \(n=3\). No term of \(G\) can contribute at the required weight. For \(r=1\), writing \(m=p-1\), multiplicities \(A,B,C\) of the three face monomials must satisfy \(3A=m,\ A+2B=m,\ B+2C=m\). Thus for \(p\equiv1\pmod3\),
\[
a_1=\frac{m!}{((m/3)!)^3}\ne0\quad\text{in }\mathbb F_p,
\qquad N(c)\equiv a_1^r\ne0\pmod p.
\]
In particular the zero fiber cannot have \(q^2\) points.

To pass to \(\mathbb C\), suppose a quotient isomorphism existed. Choose polynomial tuples \(U(t_1,t_2)\) for the images of the three variables and \(V(x,y,z)\) lifting the inverse images of the two parameters. The certificate consists of identities
\[
F(U)=0,\qquad V(U)=t,\qquad U_i(V)-x_i=F L_i .
\]
Their finitely many coefficients generate a finitely generated ring \(S\subset\mathbb C\) over \(\mathbb Z\). A maximal ideal of \(S\otimes\mathbb Q\) gives a number-field specialization by Zariski’s lemma. The images of the generators lie in \(\mathcal O_K[1/b]\) for some nonzero integer \(b\). For every \(p\nmid b\), reducing at a prime above \(p\) therefore preserves all three identities over a finite field \(k\). They give inverse bijections between \(k^2\) and the zero fiber. The three face coefficients remain \(1\), contradicting the count for \(p\equiv1\pmod3\). Such primes avoid any finite forbidden set: take \(M\) divisible by \(3\) and all forbidden primes; any prime divisor of \(M^2+M+1\) has \(M\) of order three modulo that prime.

**Exchange test and its limit.** At \(D=W\), a certified polynomial zero fiber in dimension \(n-1\ge1\) already forces *all* fiber counts to vanish modulo \(p\) over a field carrying the certificate: the count polynomial is constant. At \(D>W\), however, a nonzero \(a_r\) with integral \(s_r<h\) makes that polynomial have degree exactly \(h-s_r\). Hence at least \(s_r+1\) values of \(c\) have nonzero count modulo \(p\). If the zero fiber is certified polynomial, these are all **nonzero** fibers and obstruct a coordinate.

I checked this distinction exactly on the exchange pair \(A(T)=u+T^2,\ B(T)=v^2T^3\). Before exchange, \(t-A(B(t))=t-u-v^4t^6\) is a graph, so the exchanged \(H=t-B(A(t))\) has an independently certified polynomial zero fiber by `exchange_fixedPoint_quotients`. For every \(c\), each pair \((s,v)\) gives exactly one point of \(H=c\): set \(t=c+v^2s^3,\ u=s-t^2\), with inverse \(s=u+t^2\). Thus every fiber has exactly \(q^2\) points. With weights \((2,1,1)\) on \((u,v,t)\), \(D=8>W=4\); for odd \(q\) the diagonal coefficient at \(j=h/2\) is, up to sign, \(\binom{3h/2}{h}\). It vanishes: \((1+T)^{3h/2}=(1+T^q)(1+T)^{h/2-1}\) has no \(T^h\) term. Merely finding the diagonal exponent in the expansion would therefore give a false obstruction.

The missing result is an independently certified polynomial quotient with a **nonvanishing** nonzero-fiber obstruction persisting in good characteristics. The weighted family supplies persistence but fails the quotient hypothesis; the exchange example supplies the hypothesis but no discrepancy. These are paper results, not a Lean proof of either requested theorem.
