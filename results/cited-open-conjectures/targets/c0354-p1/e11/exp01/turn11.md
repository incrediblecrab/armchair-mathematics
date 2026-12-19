REPORT:

**No counterexample.** At slack \(d=n-p-q=15\), no clique containing at most one type with \(a+b=7\) exceeds the best product. The search covered all \(264{,}628\) pairs \(2\le p\le q\le728\), and a separate bound excludes every \(q\ge729\).

| \((n,p,q)\) | Best product | Exact result from the trace graph |
|---|---:|---|
| \((19,2,2)\) | \(71{,}796\), attained at \(r=3,4\) | No top type is feasible. The maximum is exactly \(71{,}796\); combining the tied splits gains nothing. |
| \((22,3,4)\) | \(206{,}440\), attained at \(r=3\) | The maximum is \(206{,}438\) with no top type and \(206{,}439\) with exactly one. Deleting either top type from the product attains the latter bound. |

The finite certificate checked **4,212,214 single-top inequalities**. With no top type, layer bounds cleared 257,180 parameter pairs; branching on the first selected type with \(a+b=6\) or \(5\) cleared another 6,702. Of the last 746 pairs, weighted covers by classes of pairwise incompatible types cleared 725 directly and 21 after a dominance branch. Each class contributes at most its multiplicity to a clique, and the classes cover every vertex to its exact integer weight.

**Replay:** The standalone Python block in Turn 10 regenerates the certificates. `TRACE15_RANGE=lo:hi` selects a slice of the 746 residual pairs, and `TRACE15_CERT=path.gz` emits the actual class members and multiplicities. The default replay checked both priority cases, including all within-class incompatibilities.

**Large parameters:** The earlier \(q\ge729\) estimate depended on prior layer caps; the new exclusion does not. Independently computed caps give
\[
R(747)=\frac{14420878075198449916}{14421210073978362507}<1,
\]
which covers \(q\ge753\). For all 17,748 pairs with \(729\le q\le752\), the lower layers together weigh at most half the best product, and one top type contributes at most the other half.

Thus the proposed mechanism is ruled out at slack 15. Combined with the stated two-top reduction, this gives product optimality at slack 15; adding a free coordinate then gives it at slack 14 as well. It does not settle the conjecture at arbitrary slack.
