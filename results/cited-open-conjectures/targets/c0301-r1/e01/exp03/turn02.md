REPORT:

No counterexample was found. For all three scaled boundaries, the path-only and cap-only counts agreed at every weight through \(5L\), including the overlap range \(4L\le w\le5L\). The two sets first differ at \(w=2L\), with exactly \(n\) arrays on each side.

Each table entry is **both** the path-only count and the separately computed cap-only count, in increasing weight order. Both counts are zero below the listed range.

| \((n,L)\) | Boundary \((k_0,\ldots,k_n)\) | Weights | Count on each side |
|---|---|---|---|
| \((3,3)\) | \((1,2,2,1)\) | \(6\)–\(15\) | 3, 4, 9, 16, 34, 52, 96, 152, 256, 382 |
| \((4,3)\) | \((1,2,2,2,1)\) | \(6\)–\(15\) | 4, 10, 26, 55, 123, 236, 454, 825, 1486, 2543 |
| \((3,5)\) | \((2,4,4,2)\) | \(10\)–\(25\) | 3, 6, 16, 30, 60, 106, 195, 324, 553, 884, 1430, 2228, 3483, 5278, 8010, 11882 |

The enumeration distributed each size’s multiplicity among all parity-allowed colours. For each array, the maximum path sum was computed row by row: each cell’s frequency was added to the larger of its available predecessor sums at sizes \(i-1\) and \(i+1\), with the prescribed boundary labels included.

The product check was exact over one full modulus \(2nL\) in each case. Counting both residues of each theta factor and the modulus prefactor, the numerator multiplicity of \(1-q^d\) was zero unless \(d=Lt\), and then was \(n\) for even \(t\) and \(n-1\) for odd \(t\). This is precisely the numerator obtained by capping every allowed frequency at \(L-1\). Thus the signed coefficient discrepancy was zero in all 58 comparisons. The proposed overlap mechanism did not break cancellation in the tested range; this supports, but does not prove, Conjecture 4.2.
