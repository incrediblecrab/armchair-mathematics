REPORT:

**No profile survives, for either long-arm flag.** Conditional on the supplied block and even-path reductions, the hypothesis holds. Degrees \(d_v=6,7\) contradict the exact deletion constraint. For every \(d_v\ge8\), the distance levels give \(R-r>1/2\) without a long arm and \(R-r>1/10\) with one. Neither argument assumes \(v\) has maximum degree. This closes the specified high-degree case; it is not an independent verification of the earlier reductions.

**Trace and deletion.** On a block edge \(xy\), one endpoint must have another neighbor of degree strictly smaller than the opposite endpoint. Otherwise, deleting \(xy\) costs, at each endpoint of degree \(q+1\), at most
\[
\frac{q}{q+\sqrt{q(q+1)}}<\frac12
\]
times the removed weight. This contradicts minimality since the edge is not a bridge and its deletion cannot lower radius.

Consequently two unarmed vertices of degree at most five cannot be adjacent: trace successively to an incident edge of strictly smaller degree product. Both degrees stay at most five, and neither endpoint can border an armed root by the supplied low-degree reduction, so the trace cannot terminate. Also, the least unarmed degree \(p\) is at least four. Otherwise take an unarmed vertex of degree \(p\le3\) and its minimum-degree neighbor. That neighbor is unarmed, and has no neighbor of degree below \(p\), since armed roots have degree at least three. This edge admits no trace step.

Now split each surviving edge’s exact gain as
\[
b_u b_w-a_u a_w
=(b_u-a_u)(a_w+b_w)/2+(b_w-a_w)(a_u+b_u)/2.
\]
At a neighbor \(u\) of \(v\) of degree \(q+1\), \(q\ge2\). At most one surviving neighbor is on an arm; every block neighbor has average inverse-degree factor at most \((1/\sqrt3+1/\sqrt2)/2<13/20\). Thus the gain charged to \(u\), divided by \(a_u\), is at most
\[
\frac{1+(q-1)13/20}{q+\sqrt{q(q+1)}}
\le\frac{13q+7}{40q+8}\le\frac38.
\]
Here \(\sqrt{q(q+1)}\ge q+2/5\). For \(d_v=6,7\), \(3/8<1/\sqrt{d_v}\), since \(63<64\). Summing over \(u\) gives strictly less than the removed weight, the opposite of the required deletion inequality.

**Distance-level certificate for \(d=d_v\ge8\).** Let \(s_0,\ldots,s_h\) be the block level sizes from \(v\). Then \(s_0=1,\ s_1=d\), and every interior level has size at least two by biconnectivity. Write \(\ell=1\) if there is a length-two arm, zero otherwise. The eccentricity of \(v\) gives \(r\le h+1+\ell\).

Pad each block degree \(b\) to \(c=\max(4,b)\), and put
\[
M_i=5+\sum_{|j-i|\le2}(s_j-2)_+,\qquad
g(x)=\sqrt{x}/2+2/\sqrt{x}.
\]
\(M_i\) bounds the padded degrees at level \(i\) and its neighbors: each block neighborhood lies in three consecutive levels. Charge \(1/(c\,g(M_i))\) per incidence at a level-\(i\) vertex. The two charges on an edge fit within its weight, because each endpoint’s \(g(M_i)\) bounds \(\sqrt{c_x/c_y}+\sqrt{c_y/c_x}\). Obtaining the full level charge \(s_i/g(M_i)\) therefore costs at most \((4-b)_+/8\) extra per vertex.

Only armed roots need this extra payment. With \(t=1/\sqrt2\), attaching a short or long arm gains, respectively, at least
\[
\frac{1-t/2}{\sqrt{b+1}},\qquad t+\frac{t}{2\sqrt{b+1}}
\]
over the block index: the loss on existing edges charged to that root is at most \(t/(2\sqrt{b+1})\). For each \(b=2,3,4,5\), exact radical comparison gives more than \(1/40\) left after padding and reserving \(3/5\) for a long arm. For \(b\ge6\) there is no padding cost and the long-arm reserve still fits. If \(M_i=5\), every vertex at level \(i\) is armed: an unarmed vertex there would require an unarmed neighbor of degree at least six by the trace. Hence that level can pay its own penalty \((g(5)-2)/2<1/40\).

For the remaining levels use
\[
s_i/g(M_i)\ge 2t_i\sqrt{s_i}-t_i^2g(M_i),
\qquad
t_i=\begin{cases}1/2&s_i=1,\\1/\sqrt2&s_i\ge2.\end{cases}
\]
At \(g=2\) the baseline is at least \(h\), with additional credit \(\sqrt2(\sqrt{s_j}-\sqrt2)\) for each \(s_j>2\). In each window containing level 1, insert its excess first: its cost in \(g\) is \(g(d+3)-2\). Every other excess costs at most \((\sqrt{s_j}-\sqrt2)/2\). This follows from \(g(Y)-g(X)\le(\sqrt Y-\sqrt X)/2\) for \(Y\ge X\ge4\); for the first excess in a window without level 1, start with \(g(6)-2<(\sqrt3-\sqrt2)/2\). An ordinary excess pays in at most five windows with \(t_i^2\le1/2\), so its credit covers its cost since \(\sqrt2>5/4\).

Level 1 pays only in windows \(0,\ldots,3\), with total coefficient at most \(7/4\). Thus
\[
R\ge h+\frac35\ell+F(d),\qquad
F(d)=\sqrt{2d}-2-\frac74\bigl(g(d+3)-2\bigr).
\]
The entire unbounded tail is covered by
\[
F(d)-F(8)\ge(\sqrt2-7/8)(\sqrt d-\sqrt8)\ge0,\qquad
F(8)=\frac{11}{2}-\frac{105}{8\sqrt{11}}>\frac32,
\]
where the final squared comparison is \(32^2\cdot11-105^2=239>0\). Subtracting \(r\le h+1+\ell\) gives the two stated margins. The bound is weakest at \(d=8\) and is independent of \(n,r\), so there is no gap between a finite search and the tail. No graph counterexample was found.
