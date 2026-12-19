REPORT:

**No counterexample was found.** For \(k=r\), the padded sequence has exactly the conjectured threshold length \(r+2r(q-1)=2rq-r\). Every family below contains an \(rq\)-term zero sum for **every** \(q=2^n\), \(n\ge1\).

| Family | Exact result |
|---|---|
| Ten distinct five-bit columns, \(r=5\) | Of all \(\binom{32}{10}=64{,}512{,}240\) supports, \(64{,}459{,}632\) had an unpadded witness at \(q=4\). Of the remaining \(52{,}608\), exactly \(49{,}920\) first had one at \(q=8\). The last \(2{,}688\) needed exactly one padding zero at every \(q\ge4\); their carry states repeated with period one or two. |
| Four units and six pairs with arbitrary integer heights, \(r=5\) | After subtracting a linear combination of the four base coordinates to set the unit heights to zero, all 32 odd-total-height classes modulo 2 needed exactly three padding zeros. All 2,048 odd-total-height classes modulo 4 had an unpadded witness, with **2,025 to 90,639 indexed unpadded witnesses** per class. Even total height already gives an unpadded witness at \(q=2\). |
| \([I\mid F]\), binary tridiagonal \(F\) | All 74,898 labeled matrices in ranks 1 through 6 were ruled out. At rank 6, 49,984 split into smaller blocks, 15,355 had an unpadded witness by \(q=4\), 46 first had one at \(q=8\), and 151 repeated an accepting carry-state set. |

These are all-exponent conclusions, not extrapolations. At \(q=2\), the XOR of all columns is the XOR of at most \(r\) basis columns; replacing those columns by padding zeros gives the required length. An unpadded witness scales by doubling its multiplicities. In the remaining cases, the binary carry computation repeated the entire map from reachable carry to minimum padding used, so all subsequent acceptance decisions repeat.

For a concrete case where **no unpadded witness ever works**, take column bitmasks \((1,2,4,8,15,16,23,27,29,30)\), least significant bit first. At \(q=4\), one padding zero and multiplicities \((3,3,2,0,3,0,3,1,2,2)\) give length \(20\) and coordinate sums \((12,12,12,8,8)\). The minimum padding was \(2\) at \(q=2\) and \(1\) thereafter; the carry map at \(n=6\) equaled that at \(n=4\).

**Verdict:** the counterexample hypothesis is dead for the enumerated families. The evidence supports Conjecture 1.1 there, but does not settle it in general.
