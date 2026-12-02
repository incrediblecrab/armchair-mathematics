REPORT:

**No Cartesian power in this family is a counterexample.** Every power with \(n\ge2\) fails distance-regularity at layer 4: two vertices at distance 4 from the same origin have **20** and **4** neighbors in layer 3.

The witnesses are reproducible. Take \(F=\mathbb F_2[z]/(z^{11}+z^2+1)\), with factor edges \((x,p)\sim(x+h,1-p)\) for \(h\in\langle z^{89}\rangle\), and write \(o=(0,0)\). Exact breadth-first search gives factor inward counts \((0,1,2,3,20,21,22,23)\). In the Cartesian power, \(((z,0),o,\ldots,o)\) has distance split \((4,0,\ldots)\), while \(((z,1),(1,1),o,\ldots)\) has split \((3,1,0,\ldots)\). Cartesian distances and inward counts add, giving \(20\ne3+1\) for every \(n\ge2\).

The predicted interior win is real **for the second-eigenspace embedding**. With \(d=7n\), the split \((6,6,7,\ldots,7)\) at distance \(d-2\) gives exact margins
\[
D(d-2,d-1)=\frac{42n}{23}+6-\frac{28}{23n}>0,\qquad
D(d-2,d)=\frac{84n}{23}+8>0.
\]
But its normalized kernel value exceeds that of \((5,7,\ldots,7)\), at the **same distance**, by \(84/(253n)\). Thus there is no single \(u_{d-2}\) to insert into (2).

In fact, the embedding’s worst contraction occurs exactly at distance \(6n\). The factor score \(r^2/S_r\) has unique maximum \(63/4\) at \(r=6\). Since the product kernel averages the factor kernels, Cauchy–Schwarz bounds the product score by
\[
\frac{(\sum_j r_j)^2}{\sum_j S_{r_j}}
\le \sum_{j:r_j>0}\frac{r_j^2}{S_{r_j}}
\le \frac{63n}{4},
\]
with equality exactly when every \(r_j=6\). The interior maximum therefore persists throughout the family, but only outside the conjecture’s distance-regular domain.
