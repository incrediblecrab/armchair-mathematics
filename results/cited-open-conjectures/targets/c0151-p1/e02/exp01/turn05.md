REPORT:

**The minimum-mass consecutive pair always passes the arc test.** This rules out the unrestricted 11-cell circular family: for every choice of positive integer cell weights, \(\omega=3\) and \(\sqrt{s^+}<2n/3\). No general two-block cut was needed. This settles the proposed hypothesis, not (3) for arbitrary graphs.

Number the cells modulo 11, joining cells at cyclic distances \(3,4,5\). The cells \(0,3,6\) form a triangle; four clique cells would require four cyclic gaps of at least 3. Rotate a consecutive pair of least total weight to \(I=\{0,1\}\). Write \(n=\sum_i w_i\), \(m=\sum_{ij\in E}w_iw_j\) with each edge counted once, and \(e\) for the crossing edge mass of \(I\). The exact quadratic inequality certified was
\[
D:=4n^2-12m-6e\ \ge 0.
\]
To see why this suffices, the nine remaining cells split into three consecutive independent triples. Thus their positive spectral norm \(\sqrt{s^+(G-I)}\) is at most \(b=\sqrt{4(m-e)/3}\) by Ando–Lin. The arc test requires \(6nb\le 4n^2-9e\). Its right side is positive since \(e\le n^2/4\), and its **exact squared slack** is
\[
(4n^2-9e)^2-(6nb)^2=4n^2D+81e^2.
\]
All positive weights give \(e>0\), hence the strict bound.

**Reproducible certificate for \(D\).** Let \(A\) be the base adjacency matrix, \(A_\times\) its crossing-edge matrix for \(I\), and \(Q=4\mathbf1\mathbf1^\top-6A-3A_\times\). Then \(D=w^\top Qw\). By homogeneity scale \(w_0+w_1=2\), so every consecutive pair has mass at least 2. Write \(w=v+u\), where \(u\ge0\) is supported outside \(I\), and \(v\) belongs to the convex hull of these **19 vectors** \(V\):

- the all-ones vector;
- \(2c\) for each cyclic binary word \(c\) with \(c_0+c_1=1\), no consecutive zeros, and no three consecutive ones.

These are the vertices of the scaled feasible polyhedron. At a vertex, any path of tight pair constraints must be pinned by a zero coordinate, or it admits an alternating perturbation. If the entire odd cycle is tight, its unique solution is all ones. The recession directions are precisely the coordinate rays outside \(I\).

For fixed \(v\) and total residual mass, transferring mass between two nonadjacent residual cells makes \(D\) affine, so one can reduce the support to a clique without increasing \(D\). For all **10** residual triangles \(T\), the exact minimum of \(\sum_{i\in T}(Qv)_i\) over \(T\) and \(v\in V\) was **0**. Since \(Q_{T,T}\mathbf1=0\), subtracting the smallest residual triangle weight from all three entries cannot increase \(D\). It therefore suffices to check the **21** residual edges.

For each such edge \(ij\), start with rays \(R=V\mathbin{\|}(\mathbf e_i,\mathbf e_j)\). The following integer recursion certified all 21 cones, visiting **28,631 nodes**, maximum depth **15**:

```text
Form M[a,b] = R[a]ᵀ Q R[b]; check every diagonal is nonnegative.
Drop rays whose Gram row has no negative entry. If none remain, pass.
Among negative pairs a>b, maximize M[a,b]² / (M[a,a] M[b,b]);
use infinity for zero denominator, first pair in (a,b) order on ties.
Recurse twice: replace first a, then b, by the sum of the two rays.
```

Use all-ones first and then lexicographic binary-word order for \(V\). Dropped rays contribute only nonnegative terms; the two child cones cover the parent according to which of the two ray coefficients is smaller. Thus the computation covers continuous weights, not just a grid.

The strict inequality has **no uniform relative gap**: put weight \(t\) on cells \(0,3,6\) and 1 elsewhere. The induced \(K_{t,t,t}\) gives \(\sqrt{s^+}\ge 2t\), so \(3t/(3t+8)\le \sqrt{s^+}/(2n/3)<1\). These blow-ups approach equality from below, but none crosses it.
