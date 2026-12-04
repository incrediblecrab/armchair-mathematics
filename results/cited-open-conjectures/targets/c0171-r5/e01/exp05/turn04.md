REPORT:

**No counterexample exists in the proposed 3-sun family.** Over all arm lengths, clique-bag sizes, and independent page multiplicities, the sharp minimum is
\[
\min(R-\mathrm{rad})=\frac{3\sqrt2}{2}-\frac54>0.
\]
It is attained by the bare 3-sun: take a triangle \(c_1,c_2,c_3\) and three independent roots \(r_i\), each adjacent to the two \(c_j\) with \(j\ne i\). Its radius is \(2\). Its three degree-\((4,4)\) edges and six degree-\((2,4)\) edges give \(R=3/4+6/\sqrt8\).

Unequal arms did not improve the gap. These exact minima are all attained with singleton bags and no extra pages:

| Arm-length condition | Minimizing lengths | Minimum \(R-\mathrm{rad}\) |
|---|---:|---:|
| Positive tied lengths | \((1,1,1)\) | \(2\sqrt3-9/4\) |
| Two longest tied, third shorter | \((1,1,0)\) | \(4\sqrt3/3+\sqrt2/2-5/4\) |
| Unique longest | \((2,1,0)\) | \(\sqrt2+\sqrt3+\sqrt6/6-9/4\) |

**Why the computation covers unbounded multiplicities.** The radius depends only on the lengths \(A\ge B\ge C\). For unequal lengths, a midpoint between the two longest tips covers the graph within \(\lceil(A+B+2)/2\rceil\): use their common central neighbor if \(A-B\le1\), and a midpoint on the longest arm otherwise. For tied lengths, every vertex is at distance at least \(C+2\) from some tip, and a central vertex attains this eccentricity.

It therefore suffices to remove extra vertices without increasing \(R\). For a vertex \(v\) of degree \(D\), a sufficient deletion criterion is that every \(u\sim v\) satisfy
\[
\sum_{x\sim u,\ x\ne v}\bigl(\sqrt{D/d_x}-2\bigr)\le0.
\]
This follows directly from the edge sum: on each surviving edge, bound the product of its two endpoint weight multipliers by the mean of their squares. A clique of \(t\) neighbors of \(u\) contributes at most \(\sqrt{Dt}-2t\le D/8\) to the displayed sum, since each has degree at least \(t\).

1. Delete an extra page of minimum page degree \(D\). For each neighbor \(u\), the other \(T-1\) central vertices contribute at most \(-1\) each, where \(T\) is the total central size and \(D\le T-1\). Other pages contribute nonpositively; the two neighboring root cliques together contribute at most \(D/4\). Thus the criterion holds until no extra pages remain.
2. Delete a vertex \(v\) from a largest clique bag of size \(s\ge2\). The template has maximum degree four, so \(D\le5s-1\). For a neighbor \(x\) in an external bag of size \(t\), \(D\le4s+t-1\le4d_x\); hence neighbors of \(v\) contribute nonpositively. For an external neighbor \(u\), its neighbors not adjacent to \(v\), excluding \(v\) itself, form a clique: the page-free template is claw-free, and clique expansion preserves this. Against that clique's contribution are \(s-1\) twins contributing \(-1\) each. For \(s\ge3\), \(D/8\le s-1\). For \(s=2\), \(D\le9\) and \(\sqrt{9t}-2t\le1\) for every integer \(t\ge1\). A neighbor in \(v\)'s own bag has no positive terms. Deletion thus continues down to singleton bags.

**Exact length computation.** In the singleton graph the central triangle contributes \(3/4\). One arm, including its two root-to-central edges, contributes
\[
f(0)=\frac{\sqrt2}{2},\qquad f(1)=\frac{2\sqrt3}{3},\qquad
f(\ell)=\frac{\ell-2}{2}+\frac{\sqrt2}{2}+\frac{\sqrt3}{3}+\frac{\sqrt6}{6}\quad(\ell\ge2).
\]
In each of \(A-B,B-C,C\), reduce any value at least four to two or three of the same parity. By this formula and the radius formula, the first two reductions preserve \(R-\mathrm{rad}\); reducing \(C\) by \(2k\) lowers the gap by \(k\). That leaves **64 length classes**, whose radical sums were compared using integer-square-root bounds. This rules out the proposed family, not counterexamples in other graphs.
