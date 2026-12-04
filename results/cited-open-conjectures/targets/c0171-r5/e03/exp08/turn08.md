REPORT:

**No counterexample exists in the proposed ring family.** Let \(q\) be the terminal distance, \(T\) the larger terminal eccentricity within the block, and \(h=T-q\). The block weight with doubled terminal degrees satisfies
\[
4W\ge 2q+h.
\]
For even \(k\ge4\), a junction can reach the nearer end of any block by crossing at most \(k/2-1\) blocks. Consequently, in **every** orientation,
\[
\mathrm{rad}\le (k/2-1)q+T=kq/2+h\le kW=R.
\]
This rules out the flip hypothesis, not counterexamples to the paper’s statement in other families.

**Exact search.** Among 1,893 asymmetric equal-terminal-degree block classes of orders 3–7, 42 survived the diameter cutoff for at least one ring size. All-vertex BFS checked 1,168 orientation representatives across 67 block-size pairs. Flips changed the radius for only two pairs. The smallest gap among the BFS cases was
\[
R-\mathrm{rad}=\frac{4(\sqrt3+\sqrt6)}3-4>0.
\]
One realization is \(C_{12}\) with a leaf at every third vertex: four identically oriented copies of a three-edge path with one leaf at its first internal vertex. The degree products \(3,4,6\) have multiplicities \(4,4,8\). The radius is exactly \(6\): every cycle vertex has an antipode, and a cycle vertex whose antipode has no leaf reaches every vertex within six steps.

**Certificate beyond the finite search.** A chain of \(N\) blocks has diameter at least \(Nq\) and index \(NW+O_B(1)\). Dividing the paper’s Yang–Lu diameter bound by \(N\) gives \(W\ge q/2\), settling \(h=0\). Suppose instead that \(h>0\) and \(4W<2q+h\). Retain a length-\(T\) geodesic from one terminal \(s\), retain the other terminal \(b\), and repeatedly delete off-geodesic nonterminals of degree at most four. By the paper’s deletion inequality, doing this in an alternating ring cannot increase its index.

Write \(d\) for the remaining degree of \(b\), \(c=\sqrt2-1\), and \(u=2-\sqrt2\). Let \(L=\sum_{x\sim b}1/\sqrt{d\,d_x}\), counting the degree at \(s\) doubled. Two copies joined only at \(s\) have geodesic endpoints at distance \(2T\); releasing the doubled degrees at their outer terminals costs exactly \(uL\). Thus \(2W\ge T+c-uL\). If \(b\) was disconnected by peeling, the same bound holds without the correction and already contradicts the supposition.

For \(1\le i<q\), let \(F_i\) be the weight of the non-\(b\) edges inside the peeled radius-\(i\) ball about \(b\). In a long alternating chain, identify the two copies of this ball at each \(b\)-junction. This saves at least \(cL+F_i\) per pair, while consecutive \(s\)-junctions remain at least \(2(q-i)\) apart. The chain diameter bound now gives \(2W\ge q-i+cL+F_i\). Together the two constructions force
\[
h/2+c<uL,\qquad F_i<i+(3-2\sqrt2)L-c.
\]
Off the retained path every neighbor of \(b\) has degree at least five. If \(b\) is outside the path it has at most three path neighbors, all of degree at least two; on the path it has at most two, only one possibly a leaf. Hence
\[
L\le\sqrt{d/5}+\frac{1+1/\sqrt2-2/\sqrt5}{\sqrt d}.
\]
Exact radical comparison gives \(d\ge9\), \(h<2\sqrt d/3\), and \(F_i<(i-1/10)\sqrt d/3\).

Finally, let \(M_i\) count the edges weighted by \(F_i\). For \(q\ge2\), counting edges incident to neighbors of \(b\) gives \(M_2\ge4d-9-5F_1>5d/2\): a doubly counted edge \(xy\) contributes \(5/\sqrt{d_xd_y}\) toward its duplicate, with any deficit covered by the endpoint degree excesses above five. Cauchy–Schwarz and the adjacency trace bound on each ball give
\[
M_i\sqrt{2M_i}\le F_i(M_i+M_{i+1}+d).
\]
This forces \(M_q>(5d/2)2^{q-2}\). Explicitly, with \(f_i=(5/2)2^{i-2}\), the squared margins for doubling,
\[
2f_i-\big[(3+1/f_i)(i-1/10)/3\big]^2,
\]
are \(8171/22500\) and \(2426/5625\) at \(i=2,3\); thereafter \(i-1/10\) grows by a factor at most \(39/29<\sqrt2\).

The original four-copy ring has \(4m_B\) edges, so \(m\le\lambda_1R\) and \(\lambda_1\le\sqrt{2m}\) give \(4W\ge\sqrt{2m_B}\). For \(q\ge2\) this is at least \(\sqrt{2M_q}>2q+2\sqrt d/3>2q+h\). For \(q=1\), already \(\sqrt{2m_B}\ge\sqrt{2d}>2+h\). Both contradict the required strict deficit.
