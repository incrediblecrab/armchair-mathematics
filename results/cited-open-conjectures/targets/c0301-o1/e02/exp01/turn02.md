REPORT:

No counterexample was found. For \(A=(0,0,t,2,0)\) and \(B=(1,0,t,1,0)\), both admissible-partition counts agreed with the common product at **every degree** from zero through the indicated cutoff. The coefficients below are shared by all three series.

| \(t\) | \(M=2t+12\) | Cutoff | \([q^M]\) | \([q^{2M}]\) | \([q^{3M}]\) |
|---:|---:|---:|---:|---:|---:|
| 0 | 12 | 36 | 182 | 5,484 | 83,793 |
| 1 | 14 | 28 | 1,552 | 117,102 | — |
| 2 | 16 | 32 | 6,924 | 1,114,553 | — |
| 3 | 18 | 36 | 22,868 | 7,126,321 | — |

The partition count used the seven-row array with the prescribed boundary labels. At each vertex it added the frequency to the larger of the two predecessor path sums and rejected the array if that value exceeded \(t+2\). The product was expanded separately using integer arithmetic.

The Euler exponents extracted from the partition counts satisfied \(e_r=e_{r+M}\) in **all 144 comparisons** across the eight boundary vectors. Thus splitting the two boundary units did not change any tested count. This hypothesis looks unpromising as a source of counterexamples: the evidence supports the explicit formula in the tested range and gives no obstruction to Primc’s weaker periodicity claim, but proves neither in general.
