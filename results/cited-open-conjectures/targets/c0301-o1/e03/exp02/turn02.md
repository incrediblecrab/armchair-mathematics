REPORT:
**The midpoint exponent persists:** for each of \((1,5,1)\), \((2,3,2)\), and \((3,1,3)\), the extracted Euler exponent is \(-1\) at all eight degrees \(9,27,45,63,81,99,117,135\). This is the sign predicted by the explicit product, not a counterexample.

Starting at \(z=q^{136}\), I evaluated (4.9) and (4.8) down to \(z=1\) modulo \(q^{136}\). An independent 36-state count from the path inequalities agreed coefficient by coefficient. Stripping Euler factors from these counts gave the exponents without assuming the product. Exact coefficient checkpoints are:

| Boundary | \([q^9]F\) | \([q^{27}]F\) | \([q^{135}]F\) |
|---|---:|---:|---:|
| \((1,5,1)\) | 67 | 13,563 | 218,756,301,183 |
| \((2,3,2)\) | 59 | 11,193 | 170,773,585,757 |
| \((3,1,3)\) | 40 | 6,973 | 97,999,919,594 |

All **405 positive-degree coefficients** matched the explicit product, and all **351 comparisons** \(e_r=e_{r+18}\), \(1\le r\le117\), held. These boundaries yield no counterexample to either claim through degree 135; the computation does not establish periodicity beyond that cutoff.
