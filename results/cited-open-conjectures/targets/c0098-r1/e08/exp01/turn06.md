REPORT:
**No counterexample exists at \(p=31\).** The proposed mixed-direction bound holds for every prime. At \(31\), applying it to every pair of sections and then computing the surviving planar capacities excludes every budget with at most 31 directions. The minimum at \(31\) is therefore **32 or 33**; the computation does not decide which or settle the conjecture for all primes.

**Mixed-direction bound.** For \(g(t)=x+yt\) and \(h(t)=u+vt\), write \(g^{-1}h(t)=b+at\). The mixed secant has direction \(\mathbb F_p(b,-1,a)\). Its middle coordinate fixes the representative uniquely, so the number of mixed directions is exactly \(|X^{-1}Y|\).

Here is the orientation detail needed for the proof. Put \(W=g_0X^{-1}\) for \(g_0\in X\), and \(G=\langle W\rangle\). We may assume \(k<|X|<p\): otherwise \(|X^{-1}Y|\ge\max(|X|,|Y|)\) suffices. Left and right multiplication preserve coefficient-plane lines, and inversion is the projective map \([x:y:1]\mapsto[-x:1:y]\). Thus both \(W\) and \(W^{-1}\) have at most \(k\) points on any line. A subgroup of order less than \(p\) fixes the mean of the orbit of \(0\); fixing \(\alpha\) puts it on the line \(x+\alpha y=\alpha\). Its cosets are likewise collinear. In particular, \(|G|\ge p\).

For \(S=W,W^{-1}\), minimize \(|ST|-|T|\) over nonempty \(T\subset G\) with \(ST\ne G\). The two minima agree: \(U=G\setminus ST\) satisfies \(S^{-1}U\subseteq G\setminus T\), and reversing \(S\) gives the opposite inequality. Write the common minimum as \(\kappa\). Choose a smallest minimizer \(H\) across **both** orientations and right-translate it to contain \(1\). Its exterior minimizes in the reverse orientation, so \(|G|\ge2|H|+\kappa\). If \(H\) and \(Hg\) intersect, their images cannot cover \(G\): otherwise \(|SH\cap SHg|\le\kappa\), although this intersection contains \(S(H\cap Hg)\) of size at least \(\kappa+1\). Submodularity now makes \(H\cap Hg\) a minimizer, hence \(H=Hg\). Taking \(g\in H\) proves \(H\) is a subgroup.

Consequently \(\kappa=(c-1)|H|\), where \(c\ge2\) is the number of cosets \(sH\) met by \(S\). If \(|H|\ge p\), then \(\kappa\ge p\). Otherwise one such coset holds at most \(k\) elements of \(S\), and the rest hold at most \((c-1)|H|\), so \(\kappa\ge |X|-k\). Split \(Y\) among right cosets \(Gg\). A filled output coset contributes at least \(p\); otherwise the outputs are disjoint and each occupied coset gains at least \(|X|-k\). This proves
\[
|X^{-1}Y|\ge\min(p,|X|+|Y|-k).
\]

**Exact checks.** Exhaustive enumeration of ordered nonempty \(X,Y\) with both sizes below \(p\) found no failure among \(4,\ 441,\ 38{,}378{,}025\) pairs at \(p=2,3,5\), respectively. The orientation distinction was real: among generating four-element \(W\ni1\) at \(p=5\), 20 had a minimizing subgroup only for \(WH\), 20 only for \(HW\), and 840 for both.

**The \(p=31\) exclusion.** Mixed directions lie outside both sections’ vector planes, giving \(n_i+n_j-k\le30-d_i-d_j\) for every pair. In particular, two sections are impossible at *any* prime under a violating budget: the cut would give \(d_1+d_2\le2k-1\), whereas both are at least \(k\).

| Richest line \(k\) | Budgets after all pair cuts | After capacities through \(d=8\) | Through 9 | Through 10 | Through 11 |
|---:|---:|---:|---:|---:|---:|
| 3 | 1,146 | 15 | 4 | 1 | 0 |
| 4 | 376 | 14 | 4 | 1 | 0 |
| 5 | 122 | 7 | 3 | 1 | 0 |
| 6 | 34 | 1 | 0 | 0 | 0 |
| 7 | 7 | 0 | 0 | 0 | 0 |
| 8–15 | 0 | 0 | 0 | 0 | 0 |

The earlier triple-free reduction gives \(k\ge3\), and \(2k\le30\) gives \(k\le15\). For the final three budgets, the exact common-axis capacities allowed at most **20 of 28**, **21 of 27**, and **20 of 26** required off-axis points, respectively.

For comparison, the explicit set \(\{0\}\cup\bigcup_{i=1}^3 H e_i\), with \(H=(\mathbb F_{31}^{\times})^3\), has 31 distinct points and frame determinant \(1\). Exact pair normalization gives three axial directions and ten for each pair of axes: **33 directions**, not a counterexample.
