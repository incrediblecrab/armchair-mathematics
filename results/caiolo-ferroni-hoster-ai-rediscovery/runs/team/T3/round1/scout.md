I don’t know a pre-May-2026 result that settles Conjecture 7.3, or a certified matroid counterexample. **The strongest additional test I’d suggest is to use the Witt designs in H1.** They give explicit rank-5 and rank-6 paving matroids that attain the hyperplane packing bound, and every smaller block count is realizable. The exact counts for H1–H3 can then be tested with the paper’s formulas; the older results below supply the matroids and counting techniques, not a real-rootedness conclusion.

**H1 — Reed–Solomon graphs, stressed hyperplanes, and Steiner systems.** The graph construction is the evaluation construction of **Reed and Solomon (1960)**. At full size, it has a stronger property than pairwise agreement in at most \(r-2\) positions: every prescribed set of values on \(r-1\) distinct evaluation coordinates occurs in exactly one graph, by interpolation. The distinction is that an \((r-1)\)-set with a repeated first coordinate occurs in *no* graph.

The matroid operation is the inverse of **stressed-hyperplane relaxation**, studied by **Ferroni, Nasr and Vecchi** in *Stressed hyperplanes and Kazhdan–Lusztig gamma-positivity for matroids*. Relaxing one selected graph makes all its \(r\)-subsets bases again, without affecting the other graphs. For \(h=r\) this is circuit-hyperplane relaxation; for \(h>r\) the whole graph is not a circuit. The affine flag-count correction in H1 follows directly: each old \((r-1)\)-subset hyperplane is replaced at most once. No assertion about Kazhdan–Lusztig roots is needed.

**Witt’s designs (1938)** remove the distinct-coordinate restriction altogether. Write \(S(t,h,n)\) for a design in which every \(t\)-subset lies in exactly one block. Take \(t=r-1\) and select any \(m\) blocks as the large hyperplanes:

| Rank | Design | Realizable block counts |
|---|---|---:|
| 5 | \(S(4,5,11)\) | \(0\le m\le66\) |
| 6 | \(S(5,6,12)\) | \(0\le m\le132\) |
| 5 | \(S(4,7,23)\) | \(0\le m\le253\) |
| 6 | \(S(5,8,24)\) | \(0\le m\le759\) |

The rank-5 designs are obtained by fixing a point in the corresponding rank-6 design, keeping its incident blocks, and removing that point. Each upper endpoint is exactly \(\binom n{r-1}/\binom h{r-1}\). Thus the proposed quadratic minimization tests the **entire possible density range** for each of these four profiles, including two with \(h>r\). Even if the minimum is at an interior integer, there is no design-existence gap.

**H2 — Bose–Burton geometries and Gaussian subspace counts.** For \(K=0\) the restriction is a **Bose–Burton geometry** (Bose and Burton, 1966); when \(W\) is a hyperplane it is \(\mathrm{AG}(r-1,q)\). I don’t know a standard name for the whole family with \(K\ne0\). Its proposed flat list is exact: if \(U\not\subseteq W\), choose \(z\in U\setminus W\). Every \(w\in U\cap W\) is the difference of the two retained vectors \(z+w\) and \(z\), so the retained points span \(U\). Inside \(W\), only subspaces of \(K\) are spanned.

Classical Gaussian-binomial enumeration (e.g. **Stanley, *Enumerative Combinatorics* 1**, 2nd ed., 2012) gives the stated multiplicity. After choosing the three subspaces in the successive quotients, layer \(j\) has \(q^{v_j\sum_{i<j}(u_i-v_i)}\) lifts into the earlier layers. There is also a useful **upper-interval check** independent of that count: above \(U\not\subseteq W\) the interval is the *full* subspace lattice of \(V/U\); above \(U\subseteq K\) it is the same restriction construction on \(K/U\subseteq W/U\subseteq V/U\).

**H3 — Vámos, 2-sums, and exact interlacing.** **Oxley, *Matroid Theory*, 2nd ed. (2011)** is a source for both the Vámos matroid and the 2-sum rank rules; **Brylawski (1971)** treated the underlying series and parallel connections. In particular, \(n_i=s_i\) attaches a circuit and is just a series replacement of the marked point. That gives a small independent check before using larger uniform blocks.

The important flat-enumeration boundary is **\(j_i=s_i-1\)**. From the 2-sum rank formula, adding the next block element then raises rank exactly when \(p_i\notin\operatorname{cl}_N(S\cup J)\). Below that boundary it always raises rank; for \(s_i\le j_i<n_i\) it never does. Missing unmarked elements must separately lie outside \(\operatorname{cl}_N(S\cup J)\). These tests make the compressed enumeration exact without treating all unsaturated blocks alike.

For the secondary test, use **common interlacing**, not alternation of the two summands’ roots (cf. **Marcus, Spielman and Srivastava, 2015**). For real-rooted degree-\(d\) summands with increasing root lists \(\alpha,\beta\), including multiplicity, the exact criterion is
\[
\max(\alpha_i,\beta_i)\le \min(\alpha_{i+1},\beta_{i+1})\qquad(1\le i<d).
\]
Sturm isolation suffices, using a gcd to recognize shared roots exactly. Failure here obstructs that proof strategy only. For the conjecture itself, the decisive test is the Sturm count of the square-free part of \(H^*\), or a negative exact quadratic discriminant for \(G\) in H1. I have no such failure to report; the conjecture remains consistent with these constructions.
