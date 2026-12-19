REPORT:
**No mirrored leaf split beats the best same-order balanced double comet.** The exact search covered all **7,528,416** admissible tuples \((n,L,a,b,d)\) for \(21\le n\le199\), using all 9,800 comet parameter choices across those orders. In every case, the split’s gap lower bound exceeded the best comet gap upper bound. This rules out the hypothesis throughout the window, not counterexamples from other tree families.

The **unique closest split by gap ratio** was \((21,12,1,3,1)\): take the path \(0,\ldots,12\), add one leaf at each of \(0,12\), and three at each of \(1,11\). Its best comparator was \(C(5,11)\). The path-deletion characteristic polynomials gave these independently checked Sturm intervals; **divide every endpoint by \(10^{15}\)**:

| Tree | \(\lambda_1\) | \(\lambda_2\) |
|---|---:|---:|
| Split | [2353373711252067, 2353373711252070] | [2350282407712482, 2350282407712485] |
| \(C(5,11)\) | [2500683514479160, 2500683514479163] | [2499310177740762, 2499310177740765] |

Thus even the closest split had a gap between **2.250943598276 and 2.250943598291 times** the best comet gap. Every other \(d=1\) tuple had ratio at least **2.507320264**. Moving the inner leaves farther inward did worse: for \(d\ge2\), the certified ratio was at least **4.932558** when \(\min(a,b)=1\), and at least **11.897198** when both leaf counts were at least two.
