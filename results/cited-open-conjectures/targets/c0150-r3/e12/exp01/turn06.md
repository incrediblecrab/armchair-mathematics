REPORT:

**No counterexample. The large-root residues distinguish four-leaf trees with two branching vertices from one another at every order.** The proposed cancellation does occur, but the next residue separates the trees. This rules out a counterexample with both trees in this family; it does not settle Conjecture 2.11 or exclude a tree in this family matching a four-arm spider.

**Exact enumeration.** Through order 80 there were **3,007,472** nonisomorphic parameter tuples and **161,009,189,796** same-order pairs. At \(k=\lfloor n/2\rfloor+1\), one finite-field evaluation of the primitive-\(k\) residue left 1,112 tied pairs. The residue at \(k+1\) separated all 1,112. Independently, evaluating the full stable specialization at \(q=7\bmod 167772161\) left 943 pairs; the product of their squared differences at \(q=3\bmod 998244353\) was \(952355893\ne0\). There was no full modular match requiring a \(D_nS_T\) comparison.

**An explicit cancellation.** In the convention \((a,b,c,e,d)\), take \((1,1,2,5,1)\) and \((1,3,1,4,1)\), both of order 11. At omitted size 3, the first tree has one fewer three-vertex arm trim but one extra way to omit a hub and its two leaves. Both complements are \(P_3\), so they cancel exactly. At omitted size 4, the first tree has one fewer complement \(P_3\sqcup P_1\), with every other term cancelling. Thus at a primitive seventh root \(\zeta\),
\[
\big[(1-q^7)(S_T-S_{T'})\big](\zeta)
=-S_{P_3}(\zeta)S_{P_1}(\zeta)\ne0.
\]
The following argument shows why the cancellation cannot persist at all orders.

### Reduction to four possible residue differences

Write \(H(F)=(1-q)^{|F|}S_F\), \(H_j=H(P_j)\), \(H_0=1\), and \(Y(a,b,c)=H(F)\) for the three-arm spider with those arm lengths. For \(s<n/2\), put \(k=n-s\). Edge inclusion–exclusion gives
\[
 (-1)^{k-1}(1-\zeta)^s\big[(1-q^k)S_T\big](\zeta)
 =\sum_{\substack{|U|=k\\T[U]\text{ connected}}} H(T-U)(\zeta).
\]
Indeed, a \(k\)-vertex component is unique, its internal edges are forced, and its boundary edges must be absent. Different tree orders are already separated by the pole order at \(q=1\).

Let \(u=\min(a+b,c+e)\), and let \(r\) be the smallest arm length with different multiplicity in the two trees, or infinity if none. Before a hub can be omitted, the complement consists of four terminal path trims. If \(r<\min(u,u')\), take \(s=r+1\). The arm multisets truncated at \(r\) agree, so the only difference is a nonzero multiple of \(H_s\). Here \(n>2s\).

**Unequal smaller side sums.** Orient the comparison so \(u<u'\), with \(r\ge u\). At \(s=u+1\), the difference is again a multiple of \(H_s\): the only new possibility besides an arm trim is omitting a whole side of sum \(u\). If this coefficient cancels, the first tree has exactly one such side and exactly one fewer arm of length at least \(u+1\). Indeed, two sides of sum \(u\) would make all four arms shorter than \(u\), already fixed by their common multiplicities. The second tree therefore has a side containing an arm of length at least \(u+1\), and its other side has sum at least \(u+1\). Hence \(n\ge2u+5\), so the **next** omitted size \(s=u+2\) still satisfies \(s<n/2\).

At this size the normalized difference is
\[
 hH_s-H_{s-1}+\mathbf1_{d\ge2}Y(a,b,1),\qquad a+b=u,\quad |h|\le6.
\]
The coefficient \(-1\) is the key: the missing length-\((s-1)\) trim costs **three** ways to trim another leaf, whereas omitting the whole side adds only **two**, one on each opposite arm. Here \(H_1=1\). Extending the omitted side one vertex along the bridge adds the displayed fork exactly when \(d\ge2\). Single path trims and newly omittable whole sides account for \(hH_s\). No retained set can lie entirely inside an arm at this size: outside any arm there are at least \(u+3\) vertices. Nor can it lie strictly inside the bridge, which would require omitting both whole sides.

**Equal smaller side sums.** Suppose \(u=u'\) and \(r\ge u\). A common smaller side \((a,b)\) can be chosen. Both its arms are shorter than \(u\), so their multiplicities are known in both trees. Two genuinely different pair types of sum \(u\) share no length; if both are available, they exhaust the four arms and are complementary, giving the same pairing.

Put \(A=1+a+b\), and call the opposite hub \(R\), with arms \(c,e\). For retained sets containing \(R\), the generating function of normalized complements, graded by omitted size, is
\[
 \left(B_aB_b+\sum_{j=0}^{d-1}Y_j t^{A+j}\right)B_cB_e,\qquad
 B_i=\sum_{h=0}^i H_h t^h,\quad Y_0=H_A,\quad Y_j=Y(a,b,j)\ (j>0).
\]
The two terms in parentheses specify whether the other hub is retained or omitted.

If \(d=d'\) but the trees differ, the two opposite arm pairs have the same sum and different minima. Take \(r\) to be the lesser minimum and \(s=r+1\). Every retained set contains \(R\): omitting its whole side costs \(c+e+1>s\), and retaining only part of one opposite arm costs at least \(A+d+r>s\). The common parenthesized factor leaves a nonzero multiple of \(H_s\).

If \(d<d'\), let \(r\) be the first multiplicity difference in the opposite arms and take
\[
 s=\min(A+d,r+1).
\]
Both opposite pairs have an arm of length at least \(r\), and \(v=c+e>v'=c'+e'\ge r+1\). Thus \(n=A+d+v>2s\). Again every retained set contains \(R\): omitting its side costs at least \(v'+1>s\), and retaining only part of an opposite arm costs at least \(A+d+1>s\). The first discrepancy in \(B_cB_e\) is a nonzero multiple of \(H_{r+1}\); the first discrepancy in the parenthesized factor is \(-Y(a,b,d)\) at size \(A+d\). When the sizes coincide, both terms occur.

Consequently, up to sign and nonzero scalar, it suffices to establish nonvanishing for
\[
 H_s,\qquad hH_s-H_{s-1},\qquad Y+hH_s,\qquad
 Y(1,b,c)+hH_s-H_{s-1},
\]
where the fork has order \(s<k\), \(|h|\le6\), and the expressions involving \(H_{s-1}\) need only \(s\ge2\).

### Nonvanishing certificate

For \(3\le k\le120\), the finite-field check covered **19,949,139** values of these four forms, with **zero** vanishing values. It used the first prime in the progression starting at \(k\lfloor110000000/k\rfloor+1\) with step \(k\), and \(z=g^{(p-1)/k}\) for the least primitive root \(g\). With
\[
 \alpha_i=(-1)^{i-1}(1-z)^i/(1-z^i),
\]
the exact recurrences were
\[
 H_j=\sum_{i=1}^j\alpha_iH_{j-i},\qquad
 Y(a,b,c)=\sum_{i=0}^a\sum_{j=0}^b\sum_{\ell=0}^c
 \alpha_{1+i+j+\ell}H_{a-i}H_{b-j}H_{c-\ell}.
\]
They expose the component of a path endpoint or of the fork hub. The SHA-256 of the successive `k:p:product` lines, each newline-terminated, was `5ad42c00e4df53142f3c8d18a539f19e5f9a93a0ef9aa1ee6181a6efde23fa8c`. Because \(z\) has exact order \(k\) and every denominator has index less than \(k\), a modular nonzero certifies nonvanishing at a complex primitive root.

For **all \(k\ge121\)** take \(z=e^{2\pi i/k}\), \(\delta=|1-z|<D=1/19\), \(c_0=9/10\), and \(x=D/c_0\). Since \(|\alpha_i|\le\delta^{i-1}\), induction in the path recurrence gives, for \(R_j=H_j/H_{j-1}\),
\[
 |R_j-1|\le x/(1-x)=10/161,\qquad |R_j|>c_0.
\]
For \(j\ge2\), isolating \(\alpha_2/R_{j-1}\), using \(|\alpha_2|\ge\delta/2\), and bounding the remaining terms geometrically gives
\[
 |R_j-1|/\delta\ \ge\
 \frac1{2(1+10/161)}-\frac{x^2}{D(1-x)}
 =\frac{22121}{55062}>\frac25 .
\]

The delicate case is \(Y-H_s\), since a fork and path agree to first order in this estimate. Regard the fork as a path on \(b+1\) vertices with arms of lengths \(a,c\) attached at the **same** end; attaching them at **opposite** ends gives \(P_s\). In edge inclusion–exclusion the terms cancel unless both attachment edges are selected and the middle path has a cut. Let \(i,j\ge1\) be the attached arm runs and \(r,t\ge1\) the middle path’s two end runs. The difference is the sum of
\[
 \big(\alpha_{r+i+j}\alpha_t-\alpha_{r+i}\alpha_{t+j}\big)
 H_{a-i}H_{c-j}H_{b+1-r-t}
\]
over feasible runs. Set \(L=i+j+r+t-4\), and factor out \(H_{a-1}H_{c-1}H_{b-1}\). The remaining path ratios have modulus at most \(c_0^{-L}\).

Writing \([m]=(1-z^m)/(1-z)\), the \(L=0\) determinant has modulus \(\delta^2/|[3][2]^2|\), between \(\delta^2/12\) and \(0.09\delta^2\). For \(L=1\) the determinant divided by \(\delta^3\) has modulus either zero or \(1/|[3][4]|<0.09\). For \(L=2\) the corresponding bound is \(0.6\), using \(|[m]|\ge0.99m\) for \(m\le5\); thereafter the bound is \(2\). There are at most \(\binom{L+3}{3}\) terms at level \(L\). The entire tail, in units of \(\delta^2\), is therefore bounded by
\[
 B=4(0.09)x+10(0.6)x^2+
 2\big((1-x)^{-4}-1-4x-10x^2\big)<1/12.
\]
So the leading determinant cannot cancel: **\(Y\ne H_s\)**.

The same estimate also bounds how far apart they are. Joining paths of orders \(m,l\) gives
\[
 \left|\frac{H_{m+l}}{H_mH_l}-1\right|
 \le\sum_{i,j\ge1}\delta^{i+j-1}c_0^{-i-j}
 \le E:=D/(c_0-D)^2
\]
by exposing the runs at the join. Joining the three paths of sizes \(a,b+1,c\) and using the path ratio bound yields
\[
 0<|Y/H_s-1|
 \le\delta^2\,\frac{0.09+B}{c_0^4(1-E)^2}<\delta^2/2.
\]
This settles the integer combinations above: \(Y/H_s\) is close to, but not equal to, \(1\); \(H_{s-1}/H_s\) is within \(0.07\) of \(1\), but its distance from \(1\) is at least \((2/5)\delta/(1+10/161)>\delta^2/2\). Thus even the fork correction cannot cancel the extra isolated-leaf term. Every nonisomorphic pair in the tested family has a separating large-root residue.
