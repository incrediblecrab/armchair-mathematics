REPORT:
**No counterexample occurs in this orbit family.** Of the 24,531 invariant 33-point sets \(Y\), none met the required quartic-rank cutoff \(h\le21\). The exact rank distribution was:

| Quartic evaluation rank \(h\) | 27 | 28 | 29 | 30 |
|---|---:|---:|---:|---:|
| Number of sets | 60 | 1,305 | 10,314 | 12,852 |

Even at the minimum rank \(27\), a reduced \((3,5,5)\) cut would give 42 residual points with \(r=12+33-27=18\). The 16th allowed tuple is \((2,1,0,2)\), so \(H'_{16}(5,3)=55\): the best case falls **13 points short**.

The computation covered all \(2^{21}=2,097,152\) unions of the nine fixed points and twelve triple orbits. For reproducibility, let \(T\) be the projections of the selected triples to \([x_1:x_2:x_3]\), and \(P\) the projections of the selected fixed points. Modulo the surface equation, every quartic has a unique form \(A_4+x_0A_3+x_0^2A_2\). Evaluation at the three distinct \(x_0\)-values above each point of \(T\) separates these coefficients, while fixed points evaluate only \(A_4\). Thus the exact rank is \(\operatorname{rk}_4(T\cup P)+\operatorname{rk}_3(T)+\operatorname{rk}_2(T)\), computed by elimination over \(\mathbb F_4\).

For every nonempty union, \(75-n-H'_{r-2}(5,3)<0\); only the empty union attained equality. No set therefore warranted a quintic-cut or Jacobian test. This rules out the proposed search family, not the general conjecture.
