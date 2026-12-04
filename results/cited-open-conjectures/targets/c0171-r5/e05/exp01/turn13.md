REPORT:

**No counterexample exists outside even paths.** The bridge replacement works, and the summed deletion inequalities give a stronger bound than the proposed \(24\sqrt\Delta\). This reduces a hypothetical least counterexample to **19,718 integer tuples**. An exact index bound excludes every tuple; the minimum squared ratio in the final test is \(17956/17787>1\). The tuples are necessary conditions, not graph witnesses.

**1. Reduction to one core.** Choose a violator of least cycle rank, then least order. It is not a tree: attaching a leaf at degree \(d\) gains at least \(\sqrt{d+1}-\sqrt d\) in \(R\), directly by bounding each old neighbor’s reciprocal square-root degree by \(1\). A nonpath tree can be grown from its diameter path, with the first attachment at degree two. Its radius equals that of the path, and even in the worse parity its gap is at least \(\sqrt2-3/2+\sqrt3-\sqrt2>0\).

Suppose a bridge \(ab\) has cyclic sides \(A,B\), with endpoint eccentricities \(K=\mathrm{ecc}_A(a)\ge H=\mathrm{ecc}_B(b)\). Replace \(B\) by a path of length \(H\) starting at \(b\). Every eccentricity on \(A\) is unchanged. Before and after replacement, every vertex on the \(b\)-side has eccentricity at least \(K+1\), whereas \(a\) has eccentricity \(\max(K,H+1)\le K+1\). Thus the radius is unchanged, including in a tie.

With a temporary leaf at \(b\), Yang–Lu bounds the old side’s index below by \((H+1)/2+\sqrt2-1\), exactly the replacement path’s index with that leaf. Restoring \(a\)'s degree subtracts \((1-1/\sqrt{d_a})/\sqrt{d_b}\) on the old side and \((1-1/\sqrt{d_a})/\sqrt2\) on the new one. Since \(d_b\ge2\), replacement cannot increase \(R\). It lowers rank and retains a cycle, a contradiction. The exact rooted-side experiment also preserved radius in all 8,965 comparisons, including 6,049 ties.

Consequently there is one bridgeless cyclic core. The pendant reductions leave one leaf per selected core vertex, with at most one leaf extended to a two-edge arm. For clarity, shortening a terminal arm of length at least two by one saves at least \(1/2\): the saving is \(1/2\) or, for length two rooted at degree \(d\ge2\), \(1/\sqrt2-(1-1/\sqrt2)/\sqrt d\). Shortening two such arms costs at most one radius. Shortening one arm by two also costs at most one: from a center of the shortened graph, move one step toward the restored tip if that tip is two beyond the old radius. Finally, a deepest off-core branching vertex must now have a leaf child. Deleting that leaf preserves the remaining eccentricities because at least two other branches at its parent remain. The same argument removes a short arm at any core vertex with multiple arms.

**2. The deletion budget.** Every core-edge deletion must strictly increase \(R\): it cannot lower radius and it lowers rank. The exception to check is a deletion leaving an even path. Restoring that edge gives a cycle with at most two arms on adjacent cycle vertices. For cycle order \(N\ge4\), the longer arm’s root has eccentricity at most \(\lfloor N/2\rfloor\), and growing the arms from the cycle gives \(R\ge N/2\). For a triangle the radius is at most two, covered by \(R\ge\sqrt{n-1}\) when \(n\ge5\); the smaller cases have radius one.

Also, every core vertex has **total degree at least three**. Indeed, at a degree-two cycle vertex delete the edge to its smaller-degree neighbor, of degree \(d\). Write \(q_d=\sqrt{d/(d-1)}-1\). Relative to the deleted weight, the gains elsewhere are at most \(2q_2<1\) for \(d=2\), and at most \(q_2+q_d(d-2+\sqrt2)\) otherwise, since at most one neighbor is a leaf. At \(d=3\) this is \(\sqrt3+\sqrt{3/2}-2<1\); for \(d\ge4\) it is at most \(1/2+7(\sqrt2-1)/6<1\). Either way deletion would decrease \(R\).

Write \(D=\Delta\), let \(k_v\) be core degree, and \(b_v=d_v-k_v\in\{0,1\}\). Let \(C_v\) be the sum of incident **core** edge weights and \(P_v\) the incident arm-edge weight, zero if unsupported. Set
\[
\ell_d=\tfrac12-(d-1)q_d
      =\tfrac12(\sqrt d-\sqrt{d-1})^2>\frac1{8d},\qquad
A=\sum_v\ell_{d_v} C_v,\quad M=\sum_v b_vq_{d_v} C_v,\quad P=\sum_vP_v.
\]
Summing the exact increments \(R(G-e)-R(G)\) over core edges gives
\[
0<\sum_v\left[\big((k_v-1)q_{d_v}-\tfrac12\big)C_v
                         + k_vq_{d_v}P_v\right]\le -A-M+P/2 .
\]
This verifies the proposed strict bound: \(C_v\ge k_v/\sqrt{d_vD}\) and \(P_v\le b_v/\sqrt{d_v}\). It also implies there is at least one support.

Stripping all outer leaves saves less than one in \(R\), by minimality, since it costs at most one radius. In particular \(\sum b_v/\sqrt{d_v}<2\), stronger than the proposed \(3\): reattaching each leaf gains more than \(1/(2\sqrt{d_v})\), also for the long arm, whose tip is reattached to form degree two.

A sharper use of the same stripping step is decisive. The saving is at least \(P-3M/2\). The linear increase on surviving core edges is at most \(M\); the cross term on an edge between two stripped supports is at most half its contribution to \(M\), since \(q_iq_j\le(q_i+q_j)/2\). For the long arm the saving on its two edges is at least \(P_v\), since its excess over \(P_v\) is \(1/\sqrt2-1/\sqrt{d_v}\ge0\). Combining the two strict inequalities gives \(A+M/4<1/2\). At an unsupported vertex \(d\ell_d>1/8\); at a support,
\[
(d-1)(\ell_d+q_d/4)=1/8+(d-5/4)\ell_d>1/8.
\]
Therefore
\[
\boxed{W:=\sum_{v\text{ in core}}\frac{C_v}{k_v}<4.}
\]
In particular \(\sum_{\rm core}1/\sqrt{d_v}<4\sqrt D\). This implies both requested Cauchy bounds with \(4\) in place of \(24\): \(2R>N^2/(4D)\), and \(p^3<n(4\sqrt D)^2\), since every third vertex of a core geodesic has disjoint neighborhoods and their degrees sum to at most \(n\). Using just the originally proposed constant \(24\) and scalar bounds gave \(N\le1{,}720{,}009{,}968\). Keeping the local information in \(W\) brings the cutoff down to **58** before the final index test.

**3. The finite cutoff.** Let \(M_v\) be the maximum total degree of a neighbor of \(v\). Then \(C_v/k_v\ge1/\sqrt{d_vM_v}\), and \(2R\ge\sum_{\rm core}\sqrt{d_v/M_v}\). Cauchy and \(R<r=\mathrm{rad}\) give
\[
\left(\sum_{\rm core}1/\sqrt{M_v}\right)^2\le 2RW<8r .
\]
Use \(L=\mathrm{diam}(\mathrm{core})+1\) BFS layers from a peripheral core vertex. We have \(r\le L\): choose the long arm’s root if it exists. Choose one representative per layer. Their \(M_v\)'s sum to at most \(B=5N-2L\). Indeed, a core neighbor’s total degree is at most the population of its three adjacent layers, counting its own: excluding itself pays for its possible arm. Relative to one vertex per layer, each extra core vertex thus counts for at most five representatives. An off-core neighbor has degree at most two. Jensen’s inequality on the representatives now yields
\[
\left(\frac{N-L}{\sqrt D}+L\sqrt{L/B}\right)^2<8r. \tag{1}
\]
Since \(D\le N\), the all-vertex bound gives \(N<8L\). Using \(B\le5N\) in (1) gives
\(\sqrt{L/5}<1+\sqrt{8N/L}-N/L\le3\), hence \(L\le44\).

Let \(t\) be the number of supports, \(u=\min(t,3)\), and \(s\in\{0,1\}\) indicate the long arm. Then
\[
2r\le q:=\min(2L,N-D+2+u+s).
\]
For \(t\le3\), a spanning tree retaining all edges at a degree-\(D\) vertex has at least \(D\) leaves, so its diameter is at most \(n-D+1\), with \(n=N+t+s\). For \(t>3\), use a core spanning tree retaining at least \(D-1\) edges there. Its diameter is at most \(N-D+2\), and appending the arms adds at most \(2+s\) to its diameter.

**4. Exact exclusion.** Put \(\alpha=\sqrt{3D}/(D+3)\). For core endpoint degrees \(3\le i,j\le D\),
\[
(ij)^{-1/2}\ge\alpha(1/i+1/j).
\]
Summing gives a core contribution at least \(\alpha(N-\sum_{b_v=1}1/d_v)\). Each attached leaf supplies the compensating \(1/\sqrt{d_v}\); the two-edge arm supplies at least \(1/2\) more than a single leaf. Since \(\alpha\le1/2\), each support’s net contribution is at least \(2/(3\sqrt D)\). Using \(\sqrt3>12/7\) therefore gives
\[
R\ge\frac{12DN/[7(D+3)]+2u/3}{\sqrt D}+\frac{s}{2}. \tag{2}
\]

Here is the complete integer certificate for (1) and (2). The `isqrt` test retains exactly the strict packing inequality with \(8r\) relaxed to \(4q\).

```python
from math import isqrt
from fractions import Fraction

count, max_N, minimum = 0, 0, None
for L in range(2, 45):
    for N in range(max(3, L), 8*L):
        B = 5*N - 2*L
        A = (N-L)**2 * B
        for D in range(3, N+1):
            H = D*L**3
            for u in (1, 2, 3):
                for s in (0, 1):
                    q = min(2*L, N-D+2+u+s)
                    if 4*q*D*B <= A + H + isqrt(4*A*H):
                        continue
                    count += 1
                    max_N = max(max_N, N)
                    x = 72*D*N + 28*u*(D+3)
                    y = 21*(D+3)*(q-s)
                    item = (Fraction(x*x, D*y*y), (L,N,D,u,s,q))
                    minimum = item if minimum is None else min(minimum, item)

assert (count, max_N) == (19718, 58)
assert minimum == (Fraction(17956,17787), (11,20,3,3,0,22))
```

A violation of (2) against \(R<r\le q/2\) requires \(x^2/(Dy^2)<1\). The exact minimum is strictly greater than one. Thus the bridge hypothesis does more than bound the remaining ranks: it excludes a least violator altogether, without relying on the logged rank or order screens.
