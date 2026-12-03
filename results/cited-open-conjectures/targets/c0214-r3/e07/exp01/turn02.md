REPORT:

The free-start determinant matched the row-by-row filling count in **all 165 fixed-diagonal comparisons**, including all 162 with a repeated diagonal entry. The tied-diagonal miscount hypothesis fails for the tested parameters.

For \(\lambda=(m,8,6,4,2,1)\) and \(\mu=(8,1)\), the direct count compared adjacent rows in their actual shifted columns: \(9{:}m,\ 3{:}9,\ 3{:}8,\ 4{:}7,\ 5{:}6,\ 6{:}6\), with inclusive endpoints. For each \(m\), the two methods agreed separately on all \(5,15,35\) diagonal tuples at \(t=2,3,4\), respectively. Writing \(F(t)=|\mathrm{ShPP}_{\lambda/\mu}(t-1)|\):

| \(m\) | \(F(2)\) | \(F(3)\) | \(F(4)\) | Count at \(t=4\), diagonal \((0,1,1,2)\) | \(F'(0)\) |
|---:|---:|---:|---:|---:|---:|
| 10 | 377 | 33,934 | 1,331,442 | 41,055 | \(1/1386\) |
| 11 | 516 | 58,616 | 2,771,832 | 85,750 | \(4973/12252240\) |
| 12 | 655 | 89,626 | 4,950,162 | 153,412 | \(419/1750320\) |

Independently of the determinant, counting chains of \(h\) strict ideal inclusions from the empty to the full cell poset gave \(F(t)=\sum_h C_h\binom{t}{h}\). The exact slopes \(\sum_h(-1)^{h-1}C_h/h\) decrease with \(m\) but remain positive. Expanding the same chain counts gave **strictly positive coefficients in every degree from \(1\) through \(m+12\)** and zero constant term. Thus none of these three shapes is a counterexample; the general conjecture is not decided by this test.
