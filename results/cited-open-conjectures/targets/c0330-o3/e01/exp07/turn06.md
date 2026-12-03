REPORT:

**No counterexample exists for \(k=4\) and odd \(m=n-s\ge5\), even without the joined-cluster restriction.** The proposed construction is therefore ruled out on this slice. This does not decide the conjecture for even \(m\) or other \(k\).

The direct search at \(m=5\) tested 33 peripheral isomorphism classes with arbitrary core spokes. For each of \(s=4,5\), exactly 14 classes attained equality and none beat it; the respective edge counts were 30 and 39. At \((s,m)=(4,7)\), all 1,040 peripheral classes admitting at most four exceptions to a join of two cluster graphs failed the strict budget of 38 edges.

**Why the exclusion extends to all odd \(m\).** Suppose there is a strict counterexample and take the least such \(s\) at fixed \(m\). Its complement \(J\) has no isolate: deleting a universal vertex of \(G\) would give a strict counterexample at \(s-1\), and \(s=3\) is known. Write \(d=\Delta(J)\). By Theorem 2.1(ii), strict improvement requires
\[
e(J)\ge N=\binom m2-\frac{m+3}{2}+1.
\]
Every repaired edge belongs to a \(K_{s+2}\) in the new copy, so its endpoints need a common \(s\)-clique in \(G\). Also, the copy's \(s+4\) vertices support at most four *original* \(J\)-edges: the repaired edge and the three pairs optional in \(P_4\). Thus \(N\le(m-4)d+4\).

Choose \(v\) of \(J\)-degree \(d\), put \(A=N_J(v)\), and let \(W\) be the remaining \(s+t\) vertices, where \(t=m-1-d\). Write \(F=G[A]\), \(f=e(J[W])\), and \(h=e_J(A,W)\). Degree capacity on \(A\) and the strict budget give
\[
h/2\le e(F)\le f+h-R,\qquad
R=N-\binom{d+1}{2}=td+(t^2-d-2)/2.
\]
Repairing \(va\) requires a common \(s\)-clique in \(W\). Hence for every \(a\in A\), its \(J\)-neighbors in \(W\) lie in some size-\(t\) vertex cover of \(J[W]\).

The decisive filter is this: if \(i\in W\) has \(W\)-degree \(p>t\) in \(J\) and \(x\) neighbors in \(A\) in \(J\), then, with \(r=p+1-t\),
\[
e(F)\ge \binom r2+rx.
\]
Indeed, at a \(J[W]\)-edge incident to \(i\), the common clique needs at least \(r\ge2\) vertices from \(A\): \(W\) supplies at most \(s-r\), and \(v\) cannot accompany \(A\). These vertices form an \(F\)-clique outside the \(x\) neighbors. Repairing each of the \(x\) spokes also requires \(r\) distinct \(F\)-edges from its endpoint to that outside set. None are counted in the clique.

For \(t=0\), \(W\) consists of isolates in \(J\). For \(t=1\), a nonempty \(J[W]\) must be a spanning star to avoid isolates; its hub violates the filter with \(r=f=s\) and \(x=h\). If \(J[W]\) is empty, all \(h\) attached vertices of \(A\) lie in one \(F\)-component: vertices attached to different members of \(W\) have distance at most two in \(F\) by the common-clique condition. Thus \(e(F)\ge h-1\), contradicting \(R=(d-1)/2>1\), since \(d\ge h\ge s+1\).

For \(t\ge2\), the repair bound and parity give \(d\ge t+4\). Fix a size-\(t\) cover, let \(L\) count its vertices of \(W\)-degree at most \(t\), and let \(P\) sum its other degrees. Those other vertices are mandatory in every such cover, so \(f\le P+Lt\) and \(h\le td-P\). Consequently
\[
L(d-2t)\le d+2-t^2,\qquad e(F)\le td+Lt-R,\qquad P\ge2R-td-2Lt.
\]
For \(L=0\), some vertex has \(r\ge d/2\), too costly since \(2e(F)\le d-2\). For \(L\ge1,\ t\ge3\), the first inequality fails even at its most favorable \(L\): \(1\) if \(d\ge2t\), otherwise \(t\). For \(t=2\), \(L=2\) forces \(d\le6\); \(L=1\) forces \(p\ge d-2\) and \((d-3)(d-4)\le d+2\). Both leave only \(d=6,\ m=9\).

The integer sieve through \(m=501\) returned exactly those two residual strata, \((m,d,t,L)=(9,6,2,1),(9,6,2,2)\); the inequalities above remove the cutoff. In that residual case, exact enumeration of two-vertex covers and the six \(A\)-to-\(W\) attachment sets left **19 profiles** within degree and edge capacity. **All 19 violated** \(\binom r2+rx\le e(F)\). The failure occurs before path selection: the edge savings already prevent a required common clique.
