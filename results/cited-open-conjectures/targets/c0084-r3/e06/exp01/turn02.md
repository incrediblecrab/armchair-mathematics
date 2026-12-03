REPORT:

**No type \(D_n\) coatom gives a counterexample.** The exhaustive computation in ranks 4–7 found 17,072 pairs \((x,w)\) with \(q_w(x)=0\) and a positive witness above \(x\). Every one had a literal defect-one **cover** preserving \(C=D_R(x)\cap D_R(w)\), hence belonging to \(M_J\) for every admissible \(J\subseteq C\).

| Rank | Pairs needing detection | Exactly one positive \(C\)-maximal neighbor | Most positive upward images blocked |
|---:|---:|---:|---:|
| 4 | 8 | 1 | 7 |
| 5 | 120 | 7 | 11 |
| 6 | 1,392 | 43 | 15 |
| 7 | 15,552 | 283 | 19 |

The computation constructed each \(I_w\) by reduced subwords, counted all \(n(n-1)\) signed-swap reflections before filtering for maximality, and found witnesses independently by propagating positivity down Bruhat covers.

**Why the detector survives in every rank.** For \(w=w_0s_m\), order reversal gives \(W\setminus I_w=w_0W_K\). Thus \(q_w(x)\) is one minus the number of reflections sending \(\mu=x\lambda\) to \(-\lambda\). A zero-defect point differs from \(-\lambda\) either by moving one high entry to a low index with either sign, or by changing two high signs to positive. In the first case \(P=n-m+\langle\lambda,\mu\rangle=1\). Dominance makes \(P\) nonincreasing upward; \(P=0\) is excluded, and every \(P=1\) point has a repair. So there is no positive witness above it.

In the two-sign case, write \(a<b\) for the positive high indices. Exactly \(4m\) upward labels give defect one: both signed swaps of \(p\in\{a,b\}\) with \(l\le m\). The ordinary **left** swap \(t=(m,a)\) always survives. Replacing \(\pm m\) by \(\pm a\) in the first block preserves its comparisons and fork descent; replacing \(a\) by \(m\) in the last block preserves its comparisons because \(a\) was its smaller positive entry. It is a cover: \(x^{-1}(m)<x^{-1}(a)\), while every intermediate value \(m<j<a\) has \(x^{-1}(j)<-m\), so the swap adds exactly one inversion in the inverse window.

**Sharp certificate.** Take even \(n=m+2\), \(J=K\), and \(x=(-1,\ldots,-m,n,n-1)\). Its sole maximal upward neighbor is
\[
y=(m,m+1)x=(-1,\ldots,-(m-1),-(m+1),n,m),
\]
where \((m,m+1)\) is the ordinary left swap. Indeed, maximality forces the new largest magnitude into the last position of the first block with negative sign, and forces the smaller positive entry to be replaced in the second block. The exact degrees are
\[
d_w(x)=\ell(w)=(m+2)(m+1)-1,\qquad d_w(y)=(m+2)(m+1).
\]
Thus **\(4m-1\) of \(4m\) are blocked, never all \(4m\)**. Fork-node coatoms are excluded separately by Theorem 1.7 and Lemma 6.1. This rules out the proposed counterexample mechanism, not counterexamples to §1.2 in general.
