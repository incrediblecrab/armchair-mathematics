REPORT:

No counterexample. At all **1,121** tested pairs \((s,d)\)—559 even degrees and 562 odd—exact integer comparisons gave
\[
A_1C_0>A_0C_1 \quad\text{and}\quad C_1>C_0>0.
\]
Thus \(A_1/A_0>C_1/C_0>1\) throughout the window. The other splits compensate for the negative central split in the marked model, and replacing marked counts by exact LIS counts **increases** the margin at every tested degree.

For each size and parity, \(A_1/A_0\) decreased strictly with \(d\), so its minimum occurred at the largest admissible degree. The table gives exact integer floors: an entry \(h\) encloses the corresponding ratio in \([1+h/10^{18},\,1+(h+1)/10^{18})\).

| \(s\) | Parity | Minimizing \(d\) | \(\lfloor10^{18}(A_1/A_0-1)\rfloor\) | \(\lfloor10^{18}(C_1/C_0-1)\rfloor\) at that \(d\) |
|---:|:---|---:|---:|---:|
| 300 | Even | 448 | 1358330025692968 | 1348679430736455 |
| 300 | Odd | 449 | 1351186048831973 | 1341594840202216 |
| 450 | Even | 674 | 896807894587150 | 892561434943768 |
| 450 | Odd | 673 | 899978084781674 | 895714068082619 |
| 600 | Even | 898 | 672898607075674 | 670507149845579 |
| 600 | Odd | 899 | 671116747369666 | 668732688870952 |
| 900 | Even | 1348 | 447211653345262 | 446151912592076 |
| 900 | Odd | 1349 | 446420323003116 | 445362772061709 |

I computed the exact LIS rows as \(P_{n,k}=(n!)^2[z^n](f_k-f_{k-1})\), using Bornemann’s equation (34) for Gessel’s generating functions. I formed the full integer convolutions for both models and selected the minima by cross-multiplication, not by comparing the displayed floors. The proposed mechanism is ruled out for these four sizes and degrees; the unrestricted conjecture remains undecided.
