REPORT:

No counterexample. At \(w=4\), \(r=k=9\), every tested length-63 sequence had a 36-term zero sum. More strongly, **the single-defect construction cannot work at any width or rank**.

Using bit 0 as the anchor and bits 1–4 as the forward offsets, I computed the exact indexed count \(N_{36}\):

| Base masks | Parameters tested | Minimum \(N_{36}\) | Maximum \(N_{36}\) |
|---|---:|---:|---:|
| Anchored, repetitions allowed | 78,336 | 385,736,745,240 | 2,186,312,746,536 |
| Anchored, distinct | 43,680 | 1,940,067,814,362 | 2,185,238,556,837 |
| Anchored, distinct, all of odd Hamming weight | 1,680 | 1,985,861,495,007 | 1,986,600,190,851 |

The last row’s minimum occurs for masks \((1,7,11,25)\), flipping bits 3 and 4 of mask 1 at site 0. The 16-state transfer confirmed the count. One witness is explicit: omit masks \(7,11\) at site 1 and \(1,7\) at site 2. Their shifted XOR is \(14\oplus22\oplus4\oplus28=0\). The 32 retained doubled terms therefore sum to \(2e_3+2e_4\); adding two copies each of \(e_3,e_4\) gives 36 terms summing to zero.

**The obstruction is independent of the masks.** Pair two of the three copies of each \(e_i\), and pair the \(4r\) doubled terms arbitrarily. This gives \(3r\) disjoint pairs, all with sums in \(2C_4^r\cong C_2^r\). The paper’s Theorem 2.6 gives \(s_{2r}(C_2^r)=3r\), so some \(2r\) pair sums add to zero. Their union is a \(4r\)-term zero sum in the original sequence. This rules out the hypothesis, not the conjecture.
