REPORT:

**No counterexample occurs among distance-regular binary coset graphs with \(k-2d\le\sqrt{k}\).** In the strict range, every surviving family with \(d\ge5\) has its maximum at \(d\). At equality, the two-weight condition forces a candidate code, but its quotient fails distance-regularity at shell four. This excludes the proposed range without a cutoff on \(k\); it does not settle the conjecture outside it.

Write the graph as \(Q_k/C\), taking one coordinate per distinct nonzero generator, so \(C\) has no word of weight one or two. Let \(t\) be the minimum weight of \(C^\perp\), and \(\mathcal B\) its family of weight-\(t\) supports. The corresponding characters have eigenvalue \(\theta_1=k-2t\). If \(N(P)\) counts the blocks meeting a coordinate mask \(P\) oddly, the normalized projector entry is \(1-2N(P)/|\mathcal B|\). Thus \(N(P)\) depends only on the distance \(i\) of \(P+C\), and the paper’s score is exactly \(R_i=i^2N_1/N_i\). Also, \(\mathcal B\) spans \(C^\perp\): otherwise these characters would identify two vertices, contradicting injectivity.

**The strict-range filter.** On a uniform diameter coset put \(Z=\sum_j(-1)^{x_j}\), \(e=k-2d\), and \(s=\sqrt{k}\). Pointwise \(Z\le e\). For \(t\ge4\), three-wise independence gives \(\mathbb EZ=\mathbb EZ^3=0\) and \(\mathbb EZ^2=k\). The exact certificate is
\[
0\le\mathbb E[(e-Z)(s+Z)^2]=2k(e-s).
\]
That leaves just three low-weight cases:

1. **\(t=1\).** Shell-one uniformity forces every singleton to be a minimum dual word. The graph is the cube and \(R_i=i\).
2. **\(t=2\).** Equal columns of a generator matrix of \(C\) form blocks. The minimum dual words are all within-block pairs; since they span, the graph is a product of folded cubes. Shell-one uniformity makes every block the same size \(m\ge3\). With multiple blocks and \(m\ge4\), a within-block pair and a cross-block pair both have distance two, but their negative-character counts are \(2(m-2)\) and \(2(m-1)\). Hence only a single folded cube or a product of \(K_4\)’s survives. Their scores are respectively \(R_i=i(m-1)/(m-i)\) and \(R_i=i\), both strictly increasing.
3. **\(t=3\).** Two minimum triples share at most one coordinate. If \(C\) has no weight-three word, every pair mask has distance two, so uniformity puts every pair in exactly one minimum triple. The generator columns are therefore closed under sums of distinct columns: they are all nonzero points of some \(\mathbb F_2^m\). For \(m\ge4\), the primal minimum weight is \(2^{m-1}\ge8\), so every triple mask has distance three. A minimum triple and a nonblock triple then have negative-character counts differing by **four**, contradicting uniformity. For \(m\le3\), averaging the weight on each coset gives \(d\le3\). If instead \(C\) contains a triangle, a pair on it has shell-one count. Writing \(r>0\) for the common coordinate replication and \(\lambda\le1\) for that pair’s replication gives \(2r-2\lambda=r\), hence \(r=2\). Coordinates are now edges of a simple cubic graph whose vertices are the minimum triples. By spanning, \(C\) is its cycle space. Shell-one uniformity puts every edge in the same positive number \(q\le2\) of triangles; \(3q/2\) counts triangles at a vertex, so \(q=2\). Every component is consequently \(K_4\). One component gives diameter two; multiple components fail shell two, with six backward neighbors within one factor versus two across factors.

**Equality \(e=s\), \(t\ge4\).** The nonnegative integrand above must vanish pointwise, so \(Z=\pm s\). Moreover, \(\mathbb E[Z(-1)^{x_j}]=1\) implies \(|C|/s\) is an integer. Thus \(s\) is a power of two. For \(d\ge5\), this gives \(k\ge16\), and the two coset weights \(d,d+s\) have the same parity, so \(C\) is even. Four-wise independence would give \(\mathbb EZ^4=3k^2-2k\ne k^2\); hence **\(t=4\)**.

Every pair mask now has distance two. The minimum quadruples therefore have constant pair replication \(\lambda>0\) and point replication \(r=(k-1)\lambda/3\). A triple lies in \(\tau\in\{0,1\}\) quadruples and has negative-character count \(3r-6\lambda+4\tau\). If \(C\) contained a weight-four word, three of its coordinates would represent shell one, forcing
\[
(k-10)\lambda+6\tau=0,
\]
impossible for \(k\ge16\). Hence all triples represent shell three. Their \(\tau\) is constant and thus one: every triple of generator columns has its sum among the columns. The column set is an affine space not containing zero, forcing \(C=\mathrm{RM}(1,\log_2 k)\), the evaluations of all affine binary functions.

This last candidate fails exactly where the triple test stops. Its minimum weight is \(k/2\ge8\), so **every four-mask has distance four**, but its negative-character count is
\[
N(P)=4r-12\lambda+16-8\,\mathbf1_{\{P\text{ is an affine plane}\}}.
\]
Both types of four-mask exist. At the first parameter \(k=16,d=6\), label coordinates by the four-bit integers. The masks \(\{0,1,2,3\}\) and \(\{0,1,2,4\}\) give counts **64 and 72** out of 140 minimum characters, hence projector entries **\(3/35\) and \(-1/35\)** at the same distance. The two-weight filter is genuinely attained here: the coset of \(x_1x_2+x_3x_4\) has weights 6 and 10. It is the failure of shell uniformity, not a comparison of averaged scores, that rules it out.
