REPORT:

**No counterexample. The largest certified prefix is the entire requested range, \(12\le r\le52\).** Every regular five-partite tournament in that range has a 3-balanced cycle. In fact, at least \(1{,}892{,}569/8{,}686{,}184\) of its three-per-class selections contain a Hamilton cycle.

**Seed check.** At \(r=12\), the unique worst of 86 sorted root profiles was \((6,6,6,6)\). The seed’s maximum mean total charge was \(585270/14641=40-370/14641\), enough to guarantee at least **325,600,000** Hamiltonian selections. Lowering \(w_4\) from 22 to 17 introduced exactly 46 signed score histograms modulo global reversal: 11, 15 and 17 with one \(|x|=4\) at residual charges 18, 20 and 22, respectively, and one each with two \(|x|=4\) at residual charges 0, 2 and 4. Every realization of all 46 is Hamiltonian. The unchanged seed already exceeds mean 40 at \(r=13\).

**Optimal prefix charge.** For \(x=d^+-6\), the exact rational LP produced
\[
(w_0,\ldots,w_6)=\left(0,0,\frac{40}{13},\frac{320}{39},\frac{40}{3},20,40\right).
\]
Every non-Hamiltonian selection costs at least 40. Evaluating the hypergeometric generating polynomial on all **63,358** sorted root profiles gave the worst mean at \(r=52\), profile \((26,26,26,26)\):
\[
M=\frac{33{,}968{,}075}{1{,}085{,}773},\qquad
40-M=\frac{9{,}462{,}845}{1{,}085{,}773}.
\]
Thus the Hamiltonian fraction is at least \(1-M/40\). At \(r=12\) the optimized charge gives the stronger count **186,847,353,847**.

**Local certificate.** Failure to have a spanning cycle factor reduced to 206 Hall templates. For each template and each subset \(U\), the sum of its outdegrees is at least its internal edge count plus its forced outgoing cut edges. Maximizing this bound minus \(j|U|\) over all \(2^{15}\) subsets certifies each hinge sum \(\sum_v(d^+(v)-j)_+\). Combining these bounds by the nonnegative second differences of the charge gave minimum **exactly 40**.

For selections with a cycle factor but no Hamilton cycle, the strict-order check on a minimum-cycle factor covered 41 possible cyclic length types, with 95 explicit Hamilton-cycle blockers and 251,881 reverse-unit-propagation additions including terminal checks. The ordered end cuts have at most \(b=2\) backward arcs for a two-cycle factor and \(b=6\) otherwise. An end of length \(t\) therefore requires absolute score sum at least \(t(15-t)/2-\min(t,15-t,5)-b\), with opposite signs at the two ends. Equalizing integer scores within each end and the remainder gave minimum charge at least **\(640/13>40\)**. Turns 4, 6 and 8 give the cut argument, proof regenerator and independent subset check, respectively.

**LP optimality certificate.** These five actual failed selections are tight. Number vertices \(0,\ldots,14\), with class \(\lfloor i/3\rfloor\). List cross-class pairs \(i<j\) lexicographically, starting at bit zero; a set bit means \(i\to j\). The hexadecimal vertex masks certify \(|N^+(S)|<|S|\).

| Orientation bits | \(S\) | \(N^+(S)\) | Dual numerator |
|---|---:|---:|---:|
| `09c3938874366dc48c48c48` | `247` | `6240` | 2,063,325 |
| `3b7996c89c2e3c900900900` | `7` | `4800` | 583,105 |
| `09c397893c5f81c49c49c49` | `24f` | `6248` | 3,772,785 |
| `1be5ae742d1e2e8008009f2` | `6` | `4000` | 324,480 |
| `3ffdbe79acbc4fa2f3b63b9` | `1000` | `0` | 49,920 |

Divide the numerators by \(8{,}686{,}184\) to obtain the multipliers. Their weighted sum of absolute-score histograms is componentwise at most the worst root’s expected histogram for 15 vertices, and 40 times their sum is exactly \(M\). No nonnegative absolute-score charge at threshold 40 can improve the prefix margin. These five objects certify that **optimality**, not a failure of the conjecture: each excludes a cycle only on its own 15 vertices.
