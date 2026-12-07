REPORT:

**No counterexample.** Every one of the 618 positive four-cycles found was matched or dominated in **both** moments by a dictionary design at the cycle’s exact rate. All 618 comparisons have rational primal certificates; none depends on an LP tolerance. This is evidence against the proposed mechanism, not a proof of Conjecture Σ.

The search tested 7,181 distinct scalene triangle/interior-point inputs. Of these, 1,151 had a unique positive centered, uncorrelated law. Testing all three omitted-edge matchings gave 3,453 rational systems and 618 positive cycles. In 567 cases, axis pairs and designs using the three vertices plus an axis crossing sufficed, allowing mixtures. The remaining 51 were certified by allowing rational dictionary subsets of up to four sites and mixtures of two such designs.

**Two of the three matchings are impossible throughout the proposed family.** In all 618 cycles the omitted edges were \(01\) and \(23\), with site \(3\) interior. To see why, conjugate \(-Q\) by the diagonal signs of the cycle’s bipartition. The result is irreducible and nonnegative, so its largest eigenvalue is simple and the corresponding eigenvector of \(-Q\) alternates signs. If \(x_3=\sum_{i=0}^2\lambda_i x_i\), the fourth eigenvector, orthogonal to \(1,u,v\) in \(L^2(p)\), is proportional to
\[
(\lambda_0/p_0,\lambda_1/p_1,\lambda_2/p_2,-1/p_3).
\]
Its three-to-one sign pattern cannot alternate. Since \(\rho>1\), the alternating eigenvector must therefore be \(v\). The two positive-height vertices \(0,1\) must be nonadjacent, and the interior site must have negative height and be nonadjacent to vertex \(2\).

**Rebuildable exact comparison.** Take vertices \((1,1),(-2,2),(1,-3)\), interior point \((-2/7,-2/7)\), and \(\rho=3/2\). In the table, sites are ordered as listed and conductances are ordered \(01,02,03,12,13,23\).

| Design | Sites | Masses | Conductances | \((A,B)\) |
|---|---|---|---|---|
| Interior cycle | Three vertices, then the interior point | \((17,3,3,49)/72\) | \((0,153,952,72,126,0)/5184\) | \((1/2,5/6)\) |
| Dictionary | \((1,1),(-2,2),(0,-4/3),(-3/5,-1/3)\) | \((7,2,7,5)/21\) | \((4,84,45,42,0,0)/504\) | \((4/5,4/3)\) |

Both rows satisfy (2.1) exactly. The dictionary’s third site is an axis crossing. Its fourth site \(y\) lies on the same side and satisfies \(y-(1,1)=\tfrac83\Lambda y\), certifying the leaf equation. Thus the dictionary improves **each** cycle moment by a factor of \(8/5\); diagonal scaling preserves that advantage.
