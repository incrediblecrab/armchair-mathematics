REPORT:

**No counterexample exists on 18, 19, or 20 vertices.** For each order, every unlabeled tree had a distinct pair of exact modular evaluations of \(S_T=\operatorname{ps}(X_T)\). Either evaluation alone produced ties, but none survived both.

| Vertices | Unlabeled trees tested | Distinct \(S_T(3)\) | Distinct \(S_T(9)\) | Distinct pairs |
|---:|---:|---:|---:|---:|
| 18 | 123,867 | 123,853 | 123,858 | 123,867 |
| 19 | 317,955 | 317,902 | 317,909 | 317,955 |
| 20 | 823,065 | 822,734 | 822,697 | 823,065 |

NetworkX’s Wright–Richmond–Odlyzko–McKay generator enumerated all **1,264,887** trees, with no finite-color prefilter. For root color \(c\), setting \(z=q^c\) gives the conditional coloring sum \(F_T(z)=z\prod_i(S_{T_i}-F_{T_i}(z))\): each factor excludes exactly the child color \(c\). Summing over \(c\ge0\) gives \(S_T=L(F_T)\), where \(L(z^k)=(1-q^k)^{-1}\). At both evaluation points every required denominator was nonzero modulo \(998244353\). Thus unequal residue pairs **prove** unequal stable specializations; no symbolic tie checks were needed.

Different orders cannot collide: in edge inclusion–exclusion, the empty edge set contributes \((1-q)^{-n}\), while every nonempty edge set has fewer than \(n\) components and hence lower pole order at \(q=1\). Together with the paper’s verification through 17 vertices, this establishes Conjecture 2.11 **through 20 vertices**. The search rules out the proposed range, not a counterexample at a larger order.
