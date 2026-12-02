REPORT: No counterexample. Across all **410** specified placements of the two wide joins, all **28,312** positive-degree coefficients of \(\Omega(t)=|\mathrm{ShPP}_{\lambda/\mu}(t-1)|\) were strictly positive. At fixed cap and row count, moving the wide joins **never changed the linear coefficient**, even when they became adjacent.

| Cap \(\lambda/\mu\) | Placements | Minimum \([t]\Omega(t)\) | Added rows at minimum |
|---|---:|---:|---:|
| \((8,6,5,3,1)/(5,2)\) | 161 | \(1829/8705083381776600\) | 10 |
| \((16,14,12,10,8,6)/(3,1)\) | 83 | \(1438907/192798588045663600\) | 8 |
| Same outer partition, \((3)\) | 83 | \(135263867/18123067276292378400\) | 8 |
| Same outer partition, \((2,1)\) | 83 | \(260111/34852052454408420\) | 8 |

The placement invariance has an exact explanation. An inclusion–exclusion term that selects no violation at some seam factors into two nonempty filling polynomials, so its linear coefficient vanishes. For the surviving terms, track the count with the current row’s last two entries fixed to \(x\le y\); this count depends only on \(x\). Let \(S\) be inclusive prefix summation and \(H\) the one-step delay with zero boundary. For added rows of length \(d\), summing the nonempty violation selections gives transfer \(-HS^d\) at a narrow seam and \(-(t+1)HS^{d-1}\) at a wide seam. These commute. Placement still changes the **full** polynomial: for the small cap with four added rows, \(\Omega(2)\) ranged from \(52854\) to \(58302\), while all six linear coefficients equaled \(12329/40156716600\).

The full coefficients were recovered by exact finite differences from filling counts at \(0,\ldots,m\) for each \(m\)-cell shape, with an extra evaluation at \(m+1\) and an independent count of intermediate strict partitions at \(t=2\). The placement hypothesis is exhausted for the specified ranges; the general conjecture remains unresolved.
