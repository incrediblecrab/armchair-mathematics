REPORT:

**No counterexample exists in the proposed family.** Over all layer widths, marked counts, and allowed bridge subdivisions of odd final span, the exact minimum is
\[
R-\mathrm{rad}=-3+\frac1{\sqrt3}+\frac1{\sqrt2}+\frac5{\sqrt6}
\approx 0.325698503>0.
\]
The exact search through width five identified an attaining graph. A deletion bound rules out improvement at any larger width. This settles the search hypothesis, not the conjecture for arbitrary graphs.

**Attaining graph.** Start with layer widths \((1,1,2,1,1,1)\), numbered from zero, and mark one vertex per layer. Insert two vertices on the bridge between layers 3 and 4. The ends are now distance 7 apart, and a middle singleton has eccentricity 4, so the radius is 4. The edge degree products \(2,3,4,6\) have multiplicities \(1,1,2,5\), respectively. Thus \(R=1/\sqrt2+1/\sqrt3+1+5/\sqrt6\), giving the stated gap.

**Why widening cannot help.** Treat subdivision vertices as singleton layers. From a widest layer of size \(M\ge2\), delete an unmarked vertex \(v\) if possible, otherwise any vertex. This preserves the span \(N\) and radius \((N+1)/2\): the ends remain distance \(N\) apart, and a marked middle vertex reaches every other layer along a shortest layer-by-layer path and every vertex of its own layer within two steps.

In fact the deletion strictly *decreases* \(R\). Write \(d=d_v\). Each neighbor \(u\) sees all \(M\) vertices in the chosen layer and \(t_u\le M\) on its other side. Put \(c_u=M+t_u\), \(w_u=1/\sqrt{c_u}\), and \(W=\sum_{u\sim v}w_u\). Group the neighbors by side and marked status, with \(g_u\) the size of \(u\)'s group. The other \(M-1\) vertices in the chosen layer have degree at least \(d\); each of the \(t_u\) vertices on the other side sees the whole group and has degree at least \(g_u\). Hence, using \(\sqrt{c/(c-1)}-1\le 1/[2(c-1)]\) on the surviving edges,
\[
2\sqrt d\,\bigl(R(G)-R(G-v)\bigr)
\ge \sum_{u\sim v}w_u\left[1-\frac{t_u}{c_u-1}
                      \left(\sqrt{d/g_u}-1\right)\right].
\]
Here \(t_u/(c_u-1)\le2/3\). There are at most four groups, so Cauchy–Schwarz and \(1/\sqrt{2M}\le w_u\le1/\sqrt M\) give
\[
\sum_{u\sim v} w_u\sqrt{d/g_u}
\le\sqrt{d\left(\sum w_u^2\right)\left(\sum 1/g_u\right)}
\le 2\sqrt[4]{2}\,W.
\]
The deletion bound is therefore at least \((5-4\sqrt[4]{2})W/3>0\) for the displayed scaled difference.

Stop deleting when only one doubled layer remains. If it is \(\ell\) and \(r\) steps from the ends, direct edge counting gives \(R-\mathrm{rad}=f(\ell)+f(r)-1/2\), where
\[
f(1)=\tfrac12,\qquad
f(2)=\tfrac2{\sqrt6}+\tfrac1{\sqrt3}-1,\qquad
f(j)=\tfrac3{\sqrt6}+\tfrac1{\sqrt2}-\tfrac32\quad(j\ge3).
\]
Since \(f(2)<f(3)<f(1)\) and the odd span forbids two length-two sides, the minimum uses one side of length 2 and the other of odd length at least 3. The graph above realizes exactly that case.
