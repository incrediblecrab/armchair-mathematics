REPORT:
**No counterexample to \(R\ge\mathrm{rad}\) was found. The split cap argument works under the stated minimal-cap hypotheses.** The fold seed and terminal bound both pass. The first unsupported interior inequality is the proposed lower bound on the weight of the raw geodesic tail. It fails on an explicit cap, but folding the entire ball instead gives the interior budget needed for induction.

**Fold seed.** Write \(M^2=D_2\) for the maximum nonroot degree within distance two of the root \(x\). In the seed fold, a root neighbor with \(b\) neighbors in \(N(x)\) and \(e\) other nonroot neighbors changes degree from \(d=1+b+e\) to \(q=b+2e\). Applying \(2ab\le a^2+b^2\) to the folded endpoint factors gives the exact loss coefficient
\[
\frac e2(1-d/q)+\frac b2(1-d/(2q))=\frac{d-2}{4}.
\]
Each coefficient used is nonnegative: \(q-d=e-1\) when \(e\ge1\), and \(2q-d=b+3e-1\) when \(b\ge1\). Each original incident nonroot edge weighs at least \(1/(M\sqrt d)\). Summing and using \(\sum_{u\sim x}\sqrt{d_u}\ge k^2/s\) gives
\[
W-\tfrac12R(\mathrm{fold})\ge\frac{k^2/s-2s}{4M}.
\]
The two reflected tips are at distance \(2(h-1)\) in their component, so Yang–Lu gives \(R(\mathrm{fold})/2\ge W_0\) even if other components exist.

Against the stated cap-failure inequality, this gives \(M>c\sqrt\lambda/2\) whenever \(c^2(s_0/k)^2\le4(c-2)\): equivalently, the quadratic \(k^2-cs_0s+(c-2)s^2\) is nonnegative. For \(k=2\), take \(c=33/4\), \(s_0/k\le29/48\); then \(D_2>1089/64\), hence \(D_2\ge18=18\lambda\) by integrality. For \(k\ge3\), take \(c=17/2\), \(s_0/k\le4/7\); then \(D_2/\lambda>289/16>18\).

**Strict interior: failed inference and repair.** The raw-tail estimate \(2W_{\rm out}\ge h-i-1+\sqrt2\) is false. Start with the cap path \(0,\ldots,7\), rooted at \(0\). Complete vertex \(1\) to a \(K_{36}\) with 35 new vertices, delete one edge from \(1\) to a new vertex, and join \(0\) to a different new vertex. Complete the edge \(5,6\) to another \(K_{36}\) with 34 new vertices. Attach a retained seven-edge path and a leaf at \(0\). Here \(k=2\), and the nonroot ball maxima at radii \(2,4,6\) are all \(36\): the incoming floor \(29\) holds but the next floor \(42\) does not already hold. At \(i=6\) the only outside edge is \(6,7\), giving \(2W_{\rm out}=1/3<\sqrt2\). This refutes the tail estimate, **not** the paper’s statement: the graph has radius \(7\), and its second clique alone contributes at least \(35/2\) to \(R\).

Instead let \(J_i\) count each edge inside the closed ball **once**, using cap degrees, including degree \(k\) at \(x\). Identify the entire ball across two copies of the cap \(A\). Internal edges coalesce, and no degree decreases, so
\[
J_i\le 2R(A)-R(\mathrm{fold}_i).
\]
For \(i=j+2<h\), the reflected tips are at distance \(2(h-i)\). Cap failure gives \(2R(A)=2W+2s/\sqrt k<h-2+\sqrt2+2s_0/\sqrt k\). Thus Yang–Lu gives the required upper budget \(J_i<i-1+2s_0/\sqrt k\), without subtracting a raw tail.

For the matching lower bound, take a degree-\(D\) vertex in the \(j\)-ball and let \(M^2\) be the maximum nonroot degree in the \(i\)-ball. The incoming floor ensures \(M^2\ge18\lambda>k\), so this also bounds the cap root degree. From every neighbor \(u\) charge each outgoing arc \(1/(M\sqrt{d_u})-1/(2M^2)\). Both directions together cost at most the edge weight, by \((1/\sqrt{d_u}-1/M)(1/\sqrt{d_w}-1/M)\ge0\). At most three neighbors lie on the protected geodesic; the rest have degree at least five. Since \(\sqrt d-d/(2M)\) increases through \(d=M^2\), this gives
\[
MJ_i\ge L-B/M,\qquad L=(20D-33)/9,\quad B=(5D-12)/2.
\]
Put \(a(D)=9/20+11/(10D)\), \(X=1/M\). Exactly,
\[
La(D)-D=\frac{11(13D-66)}{180D}>0,\qquad
L-B(a(D)+X)\ge 7D/72
\]
for \(D\ge18,\ X\le1/4\). Hence \((L-BX)(a(D)+X)>D\), proving \(J_i>D/(1+Ma(D))\).

The induction arithmetic passes for **every** \(p\ge0\). Write \(A_p=p^2+10p+18,\ C=2p+19/4,\ y=p+6\). The upper budget is at most \(\sqrt\lambda C\); the slack in \(j+1+2s_0/\sqrt k\le\sqrt\lambda(j+11/4)\) is minimized at \(j=k=2\), where it is \(3/4-1/\sqrt2>0\). Since \(\sqrt{A_{p+1}}=\sqrt{y^2-7}\le y-7/(2y)\), the exact certificate for \(A_p>C(1+a(A_p)\sqrt{A_{p+1}})\) is
\[
160A_py\,[A_p-C(1+a(A_p)(y-7/(2y)))]
=16p^5+330p^4+2652p^3+9765p^2+12866p+1720>0.
\]
Thus \(D\ge\lambda A_p\) and \(M^2\le\lambda A_{p+1}\) would force \(J_i>\sqrt\lambda C\), a contradiction.

**Terminal case \(h\le j+2\).** Let \(v\) have maximum nonroot degree \(D\). For each nonroot neighbor \(u\), count the directed arcs from \(u\) to nonroot vertices. If \(u\sim x\), replace the omitted arc \(u\to x\) by \(v\to u\). These replacements are distinct and none was already counted, since no original arc starts at \(v\). All \(d_u\) resulting arcs weigh at least \(1/\sqrt{Dd_u}\). Omitting \(x\) itself from \(N(v)\) leaves at least \(D-1\) neighbors, at least \(D-3\) of them off the geodesic. Therefore
\[
2W\sqrt D\ge (D-3)\frac{20}{9}+2=\frac{20D-42}{9}.
\]
Since \((20D-42)a(D)/9-D=(31D-462)/(90D)>0\) for \(D\ge18\), this proves \(2W\ge F(D)\) **without charging any root edge**.

Cap failure gives \(2W/\sqrt\lambda<2p+31/6\), using \(\sqrt2<17/12\). But \(D\ge\lambda(p+4)^2\) gives the opposite strict bound for \(F(D)/\sqrt\lambda\): the cleared polynomial has \(P(4)=54\) and \(P(5+u)=12u^3+93u^2+106u+79>0\). This closes the terminal case. The result supports the cap reduction; it does not verify the remaining global and one-block reductions needed for the conjecture.
