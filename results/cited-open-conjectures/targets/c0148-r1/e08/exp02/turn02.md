REPORT:

No counterexample from the six proposed tests. In every case, the five-variable residual was **strictly positive at every degree in the indicated interval**, with coefficient 1 at both endpoints and zero outside.

| \(r\) | \(\mu\) | Residual support for \(m=r\) | Residual support for \(m=r+1\) |
|---:|---|---:|---:|
| 3 | \((6,5,4,3)\) | \(101\)–\(251\) | \(124\)–\(340\) |
| 4 | \((7,6,5,4)\) | \(165\)–\(417\) | \(194\)–\(526\) |
| 5 | \((8,7,6,5)\) | \(245\)–\(623\) | \(280\)–\(752\) |

I computed the four-variable Schur coefficients for \((3,2,1)\) from (2.3) and (1.4) by exact polynomial arithmetic. The four nonzero shapes were \((3,2,1)\), \((3,1,1,1)\), \((2,2,2)\), and \((2,2,1,1)\). After padding each to four parts and adding \(r\) to each part, I restored the original \(\mu\)’s integral factor from (1.1). Their sum matched the four-variable evaluation product exactly in all six cases. Subtracting their five-variable hook-content specializations from the full evaluation product gave the intervals above.

The proposed overshoot does not occur: across the six residuals, **1,806 coefficients were positive and none were negative**. This rules out the aggregate test for these parameters, not a negative individual length-five Schur coefficient.
