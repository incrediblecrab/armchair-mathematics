REPORT:
**No counterexample at cycle rank 52.** The component correction eliminated every reduced direct graph before corridor lengths were assigned. This includes marked cores over the full possible range \(3\le\Delta\le105\), without a cap on marks. No survivor required a minimum-diameter spanning tree computation or an eccentricity BFS. With the supplied reductions, this excludes rank 52; it does not settle the conjecture at higher ranks.

Let \(S=n-2R\) and \(H=n+2-2r\). A counterexample needs \(S-H>0\). The exact leafless upper bounds below have common denominator \(10^8\):

| \(\Delta\) | Forest only | With component correction |
|---:|---:|---:|
| 8 | 1,455,577 | −236,993,209 |
| 9 | 5,756,582 | −249,002,292 |
| 10 | 3,237,239 | −268,747,525 |

The single-star control also excluded all leafless cases. The distinction was in **marked** cores: the single-star budget with the unconditional mark cap remained inconclusive for \(\Delta=3,\ldots,12\), whereas the component budget excluded them all.

**Reproducible integer certificate.** Write \(c\) for core degree, \(b\in\{0,1\}\) for a tail mark, \(d=c+b\), and \(a\) for direct degree. Charge each vertex the weight
\[
w=\begin{cases}
a/(a+1),&a<3,\\
1+(a-3)(c-2)/102,&a\ge3.
\end{cases}
\]
In a direct component of size \(s\) and maximum degree \(g\ge3\), these weights sum to at most \(s+g-3\), since \(\sum(c-2)=102\). Its spanning forest contributes \(s-1\), and a tree containing a \(g\)-star forces every path to miss at least \(g-2\) more vertices. Thus the charge is covered in the same tree.

Set \(T=1000\), \(u_d=\lfloor T/\sqrt d\rfloor\), \(y_d=\max(0,u_2-u_d-1)\), and \(p_3=13\). For \(4\le d\le105\), set
\[
p_d=\min\!\left(\left\lfloor2y_3y_d/T\right\rfloor-13,\ 
                 \left\lfloor(2y_4y_d-y_4^2)/T\right\rfloor\right).
\]
Every degree pair satisfied \(T(p_i+p_j)\le2y_i y_j\). With
\[
B=\left\lceil\frac{c(u_2+1-u_d)^2+b(T-u_d)^2}{T}\right\rceil,\qquad
V=B-a p_d+520(a/2-w-b),
\]
the exact check covered all **11,121** states \(2\le c\le104,\ 0\le a\le c\), omitting unmarked \(c=2\). The maximum of \(102V/(c-2)-480d-520\cdot52\) for \(c>2\) was **\(-308\)**, attained at \((c,b,a)=(11,1,11)\). For \(c=2\), the maximum of \(V\) was **\(-476/3\)**, so these marks need no count bound.

Summing with \(\sum(c-2)=102\) and mixing the maximum-degree and component bounds in proportions \(480:520\) gives \(S-H\le-308/1000\). Thus every reduced rank-52 graph cleared the target by the uniform margin **\(1+R-r\ge77/500\)**.
