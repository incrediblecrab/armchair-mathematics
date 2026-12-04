REPORT: Neither `answer_P` nor `answer_notP` was proved. Two lemmas compiled without `sorry`; their axiom dependencies were not separately audited.

`finite_corner_probes_in_prescribed_submodules` extends any finite orthonormal family with probes chosen from prescribed infinite-dimensional submodules. Taking \(A_k=T^k\) and `depth j = j` makes each \(T^k\) have only finitely many nonzero matrix entries from the even probes to the odd probes. Thus, for their respective closed spans \(U,V\) and the orthogonal projection \(Q\) onto \(V\), each \(QT^k|_U\) has finite rank.

`invariant_of_precompact_observed_moments` proves that bounded trials \(x_n\) and bounded functionals \(g_n\) yield a nontrivial closed invariant subspace if both retain uniformly positive pairings with fixed vectors, each sequence \(QT^kx_n\) has compact closure, and \(g_n(QT^kx_n)\to0\) for every \(k\).

**Remaining gap:** The probe construction supplies compactness, not the two positive pairings. A concrete next target is to choose the probes, fixed unit vectors \(a\in U,\ b\in V\), and \(\delta>0\) so that for every \(N\) some \(x_N\) in the unit ball of \(U\) satisfies
\[
|\langle x_N,a\rangle|\ge\delta,\qquad
\operatorname{dist}\!\left(b,\operatorname{span}\{QT^kx_N:0\le k\le N\}\right)\ge\delta.
\]
The normalized projection residual of \(b\) would then give \(g_N\) with the second pairing and exact vanishing through \(N\). No uniform \(\delta\) was established for arbitrary \(T\).
