REPORT:

**No 17-point counterexample exists in \(C_8^2\). The exhaustive computation gives \(g(C_8\oplus C_8)=17\).** This settles the tested case, not the conjecture for all \(n\).

For each of the 64 possible eight-point sum vectors, I checked that its contribution to the 12 direction scores totals 384 if the vector is zero and 0 otherwise. Thus the scores sum to \(384N(A)\), and a counterexample must have a nonpositive-score direction. Taking that direction as height gave 9,801 affine classes of height profiles. Exactly 525 had negative score and none had score zero.

Of those 525 profiles, 522 admitted a height-cancelling eight-point occupancy whose horizontal sumset had to be all of \(C_8\). For each row size and occupancy, I enumerated all horizontal row subsets and computed the minimum number of attainable sum residues modulo \(d=2,4,8\). For the excluding occupancy, the sum of these minima minus one per row was at least \(d-1\) for each \(d\). Kneser’s bound therefore rules out every possible stabilizer index of a proper sumset.

| Remaining height profile | Residue refinements | Rejected by doubled-fibre exchange | Rejected by inconsistent lift equations |
|---|---:|---:|---:|
| \((0,0,0,1,4,4,4,4)\) | 521,284 | 521,280 | 4 |
| \((0,0,1,3,4,4,4,1)\) | 1,755,904 | 1,755,840 | 64 |
| \((0,0,1,4,3,4,4,1)\) | 1,755,904 | 1,755,840 | 64 |

All 132 refinements surviving exchange had only singleton fibres. Writing \(x_i=r_i+4b_i\), each eight-subset \(S\) cancelling height modulo 8 and horizontal residue modulo 4 required \(\sum_{i\in S}b_i=1-\sum_{i\in S}r_i/4\pmod 2\) to avoid zero. Elimination reached \(0=1\) within 15 equations in every case. **No lift survived.**

For the matching lower bound, direct enumeration gave \(N(C_8\times\{0,1\})=0\) at size 16. Adding \((0,2)\) gave exactly 28 zero sums among the 24,310 eight-subsets.
