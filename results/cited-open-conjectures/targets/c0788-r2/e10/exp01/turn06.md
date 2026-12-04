REPORT:

**No counterexample exists at \(n=16\): the exhaustive computation gives \(g(C_{16}\oplus C_{16})=33\).** The nested-direction sieve worked; it needed only the first two levels, \(M_0\) and \(M_1\). This supports the conjecture without settling it for every \(n\).

For a 33-point set, let \(N\) count its zero-sum 16-element subsets. I checked the direction-score identity on all 256 possible subset-sum vectors: the 24 scores sum to \(3072N\). Thus if \(N=0\), some normalized direction must satisfy \(M_0\le M_1\le0\). Enumerating heights modulo 8, splitting each multiplicity between its two lifts modulo 16, and retaining equality gave:

| Occupied heights mod 8 | Coarse height orbits | Negative \(M_0\) height orbits | Zero \(M_0\) orbits |
|---:|---:|---:|---:|
| 2 | 48 | 215 | 0 |
| 3 | 1,024 | 37,887 | 0 |
| 4 | 11,520 | 522,956 | 0 |
| 5 | 64,320 | 1,554,971 | 0 |
| 6 | 179,564 | 2,709,776 | 0 |
| 7 | 228,788 | 4,298,284 | 0 |
| 8 | 108,732 | 2,417,887 | 0 |

One occupied height modulo 8 holds at most 32 distinct points, so the table covers every case. Of the **11,541,976** nonpositive height orbits, only support 8 yielded any horizontal-parity refinement passing the row tests. There were 67,584 such refinements. Just **28** satisfied \(M_0\le M_1\le0\), with \(2M_1=S(y)+S(y+8x)\).

**All 28 were excluded before lifting to \(x\bmod4\).** In each cell \((y,r)\), \(r=x\bmod2\), write \(x=r+2t\). Enumerating all 256 row masks in \(C_8\) gave exact restricted-sumset size bounds for the distinct \(t\)'s. For occupancies cancelling height and horizontal parity, Kneser’s theorem and those bounds forced parity equations for avoidance, including the carry \(\sum r/2\). None of the 28 projections had consistent cell constraints. No 33-point candidate remained.

The matching lower bound has an explicit certificate: \(A=C_{16}\times\{0,1\}\) has 32 points and \(N(A)=0\), also verified by integer subset DP. A height-cancelling 16-subset must be an entire row, whose horizontal sum is \(120\equiv8\pmod{16}\).
