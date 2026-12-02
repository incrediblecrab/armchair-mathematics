REPORT:

**Both parts of Conjecture 4.10 are false.** The counterexample is \(G=K_{2,2,2,2,2,2}\), a clique on 12 vertices with a perfect matching removed. Its degree-11 Ehrhart polynomial has exactly **7 roots on \(R\)** and **4 off \(R\)**. Deleting a vertex from a largest part gives the legal child \(G'=K_{2,2,2,2,2,1}\).

**Exact certificate for (ii).** Set \(f(y)=i^{-11}H_G(-\tfrac12+iy)\) and \(g(y)=i^{-10}H_{G'}(-\tfrac12+iy)\). At \(q=3/4\),
\[
(f'g-fg')(q)=-\frac{6247430192961677}{54617404480935690240}<0.
\]
Weak interlacing with positive leading coefficients requires this Wronskian to be nonnegative. The grid search found negative values at every requested \(N\): respectively \(3,13,32,51,55\) pairs \((r,q)\) for \(N=12,20,32,48,64\).

**Exact certificate for (i).** The parent polynomial satisfies
\[
2^{11}11!\,f(z/2)=8zQ(z^2),
\]
where
\[
Q(u)=87411u^5-8333765u^4+219501678u^3-1819237530u^2
       +4596049711u-3575490705.
\]
The Sturm chain of \(Q\) has degrees \(5,4,3,2,1,0\). Its signs at \(0\) are \((-,+,-,+,-,-)\); at \(+\infty\) they are \((+,+,+,+,+,-)\). Thus \(Q\) has exactly \(4-1=3\) positive roots, all simple, and \(Q(0)\ne0\). Hence \(f\) has exactly \(1+2\cdot3=7\) real roots. The child, by contrast, has all 10 roots on \(R\).

**Reconstruction from the lattice definition.** For a sum-zero integer vector, let \(T\) be its total positive mass and \(p_i,n_i\) its positive and absolute negative masses in part \(i\). Membership in \(sP_G\) is equivalent to \(T\le s\) and \(p_i+n_i\le s\) for every part. Necessity follows on each edge generator. For sufficiency, Hall’s theorem leaves exactly \(\max(0,\max_i(p_i+n_i-T))\) units that cannot be matched directly across parts; each can be routed in two edges via another part.

I counted these vectors part by part for \(s=0,\ldots,d\), tracking total positive and negative mass, for both parent and child. The counts independently give the numerator coefficients
\[
h_j=\binom dj^2-2r\binom{d-2}{j-1}
\]
for \((d,r)=(11,6)\) and \((10,5)\), with out-of-range binomials zero. Substitution into the paper’s \(H(s)=\sum_{j=0}^d h_j\binom{s+d-j}{d}\) gives the certificates above.
