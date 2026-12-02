**I don’t know an explicit counterexample.** The closest pre-existing extremal results I know favor the consecutively filled tree \(C\) for the **Wiener index** \(W(T)=\sum_{u<v}d(u,v)\). That makes \(C\) a plausible minimizer, but minimizing \(W\) minimizes only the all-ones Rayleigh quotient, not necessarily the distance spectral radius.

1. **Screen entire degree sequences in hypotheses 1 and 2.** Fischermann et al., *Wiener index versus maximum degree in trees* (2002), give the bounded-degree Wiener-index result. More useful here is Hua Wang, *The extremal values of the Wiener index of a tree with given degree sequence* (2008): the breadth-first greedy tree \(G_\pi\) minimizes \(W\) for degree sequence \(\pi\). Use \(\pi=(4^{m-2},3^2,1^{2m})\) for hypothesis 1 and \(\pi=(3^b,2^3,1^{b+2})\) for hypothesis 2, with exponents denoting multiplicities. Every candidate satisfies \(\rho(T)\ge 2W(G_\pi)/n\), **even if \(G_\pi\) fails the adjacency or subdivision restriction**. If this lower bound exceeds \(U_k(C)\), the difference certifies a positive margin for the whole parameter value without enumeration.

2. **For surviving subdivision cases, score triples on the original skeleton.** Root the skeleton and put \(f(s)=s(n-s)\), with \(n=2b+5\) the *final* order. For each original edge \(e\), let \(a_e\) be its original descendant-side order plus the number of selected edges strictly below it. By Wiener’s edge-cut formula, \(e\) contributes \(f(a_e)\) if unselected and \(f(a_e)+f(a_e+1)\) if selected. This handles adjacent subdivisions without a special case. When removing isomorphic choices, take orbits of **edge triples**, not triples of individual edge-orbit representatives: the latter can miss different relative placements.

3. **For hypothesis 3, score a cycle using only three paths.** Fix the labelled trial vector \(x\), put \(M=\sum_v x_v\), and let \(s_e\) be the original descendant-side \(x\)-mass. At attachment parent \(i\), let \(\delta_i\) be incoming minus outgoing subtree mass and \(P_i\) the path from the root to that parent. The weighted edge-cut identity gives exactly
   \[
   x^\top(D_T-D_C)x
   =2\sum_{i=1}^{3}\sum_{e\in P_i}\delta_i(M-2s_e-\delta_i).
   \]
   The paths are edge-disjoint. Cuts inside the moved subtrees retain their masses, and the three attachment-edge contributions are merely permuted. This gives the proposed Rayleigh screen without constructing \(D_T\); a negative change is still not a certificate.

**Exact separator for any survivor.** The Graham–Lovász tree distance-matrix inverse formula (1978) gives an alternative to power iteration. Write \(L\) for the tree Laplacian and \(\tau_v=2-\deg(v)\). For rational \(q>0\), compute
\[
F_T(q)=\tau^\top(L+2I/q)^{-1}\tau .
\]
Then **\(F_T(q)>n-1\) exactly when \(\rho(T)<q\)**. Indeed, \(D^{-1}=-L/2+\tau\tau^\top/[2(n-1)]\), so the determinant lemma gives \(F_T(\rho(T))=n-1\), and \(F_T\) is strictly increasing. Thus a marked candidate and a rational \(q\) with \(F_T(q)>n-1>F_C(q)\) would be a counterexample certificate verifiable by two exact rational tree solves. I have no such candidate or separation to report.
