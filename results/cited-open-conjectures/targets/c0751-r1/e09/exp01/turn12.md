REPORT:

**No counterexample. Every set with aligned shadows \((x,y)=A_1\) and \((z,y)=A_k\) has an odd plane direction, for every integer \(k\ge1\).** The two proposed boundary identities do **not** by themselves rule out nontrivial reciprocal pairs. Even four boundary identities can hold. The additional obstruction is the occupied-line count at \(x\)-velocity \(s=0\). This settles the aligned family, not Question 1.1 in general.

**Exact computations.** The recorded \(k=10\) pair passes both \(AA^*=BB^*\) and the \(AB\)-square test. The \(x\)-tail equations and the two proposed boundaries have binary rank 483 and permit an even, full-shadow middle. Adding the apex columns \(s=-3,2\) raises the rank to 548 and forces **every** bit at \(x=\pm11\) to zero. The same four-column test kills both extremes for all eight tested variants at each of \(k=10,11\); the ranks are respectively 548 and 596. At \(k=11\) the seed, in the log’s hex convention, was \(A=(19ff3,fc07e,1860c3,f3c79e)\), \(B=(1860c3,f3c79e,19ff30,fc07e0)\); the variants swap masks or reverse column or bit order.

At \(k=1\), an independent census of all 41,503 full-shadow outer masks found 43,888 ordered unequal pairs with equal binary autocorrelation, of which exactly **28** had square product. Four apex columns killed the extremes for 24 pairs. The other **four** admitted even, full-shadow middles, but none passed \(s=0\).

One reproducible control uses \(A=(1,3,5,15)\), \(B=(5,15,4,12)\) as **decimal** column masks and middle mask `0x100041000a1aa47251308009240050`. Outer bit \(j\) in column \(i\) denotes \((-5+3i,-5+3j)\) in the reflected lower or actual upper layer. Middle bits enumerate \((x,z)\) lexicographically from the odd coordinates in \([-11,11]\setminus\{1\}\), starting at bit zero. Include the apex \((-1,2,-1)\). This set passes all four \(x\)-apex identities. It has 46 points, but
\[
m_S(257,12,1)=45:
\]
the only repeated level is \(-264\), attained at \((-1,-1,5)\) and \((-1,0,-7)\). The complete normal-class audit gave generic count 46, odd counts in **110 of 330** single-secant-direction classes, and odd counts at **10,737 of 22,956** distinct cross-product normals.

**Why the exclusion holds for arbitrary \(k\).** Suppose an aligned set were all-even. Then \(N=|S|\) and every occupied-line count are even. Write \(A,M,B\) for the reflected lower, actual middle, and actual upper masks in \(\mathbb F_2[X^{\pm1},Z^{\pm1}]\). A lower-to-upper velocity with a nonintegral coordinate cannot occur between any other layers, so its pair count is even. This gives \(AB\) square. For \(H=AM+BM^*\), outside \(-6\le s\le5\) only the two adjacent-layer pair types counted by \(H\) occur, without triples. Thus \(H\) vanishes there. The identity
\[
(AA^*+BB^*)M=A^*H+BH^*
\]
now gives \(AA^*=BB^*\): the right side has \(X\)-width at most 20, whereas every nonzero multiple of \(M\) has width at least 22.

Put \(Y=X^3\). Unique factorization gives
\[
A=X^{-5}TU^2,\qquad B=X^{-5}TV^2,\qquad V=gY^rU^*,
\]
where \(U,V\) are coprime, normalized to minimum \(Y\)-degree zero, \(g\) is a \(Z\)-monomial, and \(r=\deg_Y U\) is 0 or 1. Indeed, removing the common factor leaves squares by the product condition; equal autocorrelations then make the coprime square roots reciprocal up to a unit. Define \(K=U^2M+V^2M^*\). Since \(H=X^{-5}TK\) and \(\deg_Y T=3-2r\), the tail bounds confine \(K\) to odd \(X\)-columns from \(-1\) to \(1+6r\).

The key calculation is that **\(H_0\) counts, modulo two, just the lower-to-middle pairs at \(x=-1\)**. For \(r=0\) this follows by coefficient extraction: \(H_0=t_2U^2M_{-1}\), where \(t_i=[Y^i]T\), since \(M_1=0\).

For \(r=1\), write \(U=a+bY,\ V=c+eY,\ T=t_0+t_1Y\). Put \(P=K_{-1}\); reciprocity gives \(K_7=g^2P^*\). At \(s=-6,5,-3,2\), the only extra pair type is middle-to-apex, with no triples. Hence
\[
H_s^2=Z^{-1}M_{-1-2s}^*.
\]
At those four indices \(H_s\) is respectively \(t_0P,t_1g^2P^*,t_1P,t_0g^2P^*\). In particular \(P\ne0\), since \(M_{11}\ne0\). Substitution shows that \((M_5,M_{-5}^*)\) is proportional to \((M_{-11},M_{11}^*)\) over \(\mathbb F_2(Z)\), with multiplier \(g^4(P^*/P)^2\). But
\[
0=K_{-11}=a^2M_{-11}+c^2M_{11}^*.
\]
Consequently \(a^2M_5+c^2M_{-5}^*=0\), leaving \(H_0=t_0K_5=t_0b^2M_{-1}\), as claimed. The same \(K_{-11}=0\) equation, after substituting the boundary values and taking a square root, gives
\[
a\,t_1^*=Zg^2c\,t_0. \tag{1}
\]

Now let \(L,C\) be the actual lower and middle \(z\)-fibers at \(x=-1\). At velocity \((0,1,w)\), all collisions outside \(x=-1\) are disjoint adjacent-layer pairs. The calculation of \(H_0\) says their total loss is even. Inside \(x=-1\) there are just \(L,C\), and the singleton apex. The extreme velocities of the two consecutive pair types are
\[
[\min C-\max L,\ \max C-\min L],\qquad
[(-1-\max C)/2,\ (-1-\min C)/2].
\]
If the lower endpoints differ, the smaller one gives exactly one collision; if only the upper endpoints differ, use the larger one. A lower-to-apex velocity cannot tie that extreme: through any middle point it is a strict weighted average of the two consecutive velocities. Thus the loss is odd, giving an odd plane direction by Proposition 2.2. To avoid it the intervals must agree. Their widths then give \(2\,\mathrm{width}(L)+\mathrm{width}(C)=0\), so **both fibers are singletons**.

For \(r=1\), the reflected \(L\)-mask is \(t_0b^2\). Its being a monomial forces \(t_0,b\) to be monomials. Since \(c=gb^*\), equation (1) forces \(a,t_1\) to be monomials too. But then \(c+eY\) is a monomial multiple of \(a+bY\), contradicting coprimality in positive \(Y\)-degree. For \(r=0\), the singleton mask is \(t_2U^2\), so \(U,V\) are monomials. Thus \(A,B\) differ only by a \(Z\)-translation, and their prescribed equal \(z\)-extrema force \(A=B\).

Finally, when \(A=B\), \(H=A(M+M^*)\). The \(x\)-tail bound confines \(M+M^*\) to \([-1,1]\) in \(x\). The identical velocity argument in \(z\) confines \(H\) to \([-3k-3,3k+2]\); subtracting the extrema of \(A\) confines \(M+M^*\) to \([-1,1]\) in \(z\) as well. Since \(+1\) is forbidden in either middle coordinate and \(x=-1\) must occur, the only unmatched middle point is \((-1,-1)\) in \((x,z)\). Both it and the apex project to zero under \(x-z\); all other levels occur in opposite pairs. Hence **\(m_S(1,0,-1)\) is odd**, closing the last branch.
