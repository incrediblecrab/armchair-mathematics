REPORT:

**The paired-parity hypothesis is ruled out as a source of counterexamples.** The triangle family has effective \(\varphi[t]\) for every positive odd \(H,k\). The centered unit-cube hexagon family has effective \(\varphi[t]\) for every positive \(k\), with or without the independently reflected interval \([-A,A]\), for every positive integer \(A\). This does not settle Corollary 7.10 in general.

At \(H=k=1\), the triangle fixed-point counts in class order \(1,(12),(123)\) are \((72,6,3)\) at \(m=1\) and \((980,18,5)\) at \(m=2\). Multiplying by the three determinant factors gives \(\varphi_2=(563,15,5)\). Its multiplicities in trivial, sign, standard order are **\((103,88,186)\)**; in particular, the sign multiplicity is \((563-3\cdot15+2\cdot5)/6=88\).

**All-parameter certificate.** I summed the two factors’ fixed counts over matching classes in \(U/2U\), multiplied by the determinant, and took every irreducible-character inner product. The entries below are the *smallest Newton coefficient across all irreducibles and all parameter differences*, separately for each indicated degree.

| Family | Parameters | Minima in degrees \(1,\ldots,d-1\) |
|---|---|---|
| Triangle | odd \(H,k\) | \(9,88,108,17\) |
| Hexagon | odd \(k\) | \(5,77,96,12\) |
| Hexagon | even \(k\) | \(24,322,435,73\) |
| Hexagon × interval | odd \(k\), all \(A\) | \(5,194,564,268,12\) |
| Hexagon × interval | even \(k\), all \(A\) | \(24,781,2374,1229,75\) |

These are exhaustive differences, not extrapolated trends. On each parity grid the counts have degree at most \(3\) in \(H\), \(2\) in \(k\), and \(1\) in \(A\): cube counts multiply at most three even/odd coordinate counts, polygon counts are quadratic or fixed-line interval counts, and the appended interval contributes \(2Am+1\) or \(1\). Thus four consecutive odd \(H\)'s, three consecutive same-parity \(k\)'s, and \(A=1,2\) suffice wherever those parameters vary. The Newton basis is nonnegative on the whole grid. Degrees \(0,d\) also had no negative coefficient. All coefficients in degrees \(d+1,\ldots,22\) vanished; this certifies the entire tail because on each parity of \(m\) the determinant convolution is polynomial of degree at most \(d\le6\) for \(m\ge d+1\).

**Face check.** At unit parameters both base families passed all **22/22** required face orbits using simultaneous whole-stabilizer witnesses. Odd scaling in either factor preserves each witness’s parity match. The odd-\(k\) hexagon also passed all **55/55** required interval-product face orbits. Even \(k\) fails already on a square: in quotient coordinates \((w_1-w_3,w_2-w_3)\), take the cube edge \((-1,*,1)\) times the hexagon edge from \((2k,0)\) to \((2k,2k)\). Negation composed with \((13)\) forces the two midpoints, whose residues are \((0,1)\) and \((0,k\bmod2)\). For even \(k\) they cannot match. Thus the intended odd-parity repair **does** fix the face obstruction, but it leaves every intermediate multiplicity strictly positive.
