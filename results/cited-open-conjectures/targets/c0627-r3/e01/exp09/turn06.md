REPORT:

**No counterexample was found.** At \(k=r\), every tested sequence of the conjectured threshold length \(2rq-r\) contained an \(rq\)-term zero sum. Some pairs of basis bodies had no witness, but the exceptional terms rescued every such case.

Write \(E=(e_i)\) for the standard basis and \(F=(f_i)\) for the second basis, with arbitrary strictly lower-triangular shear coefficients and diagonal as specified below. Body caps were \(q-1\) unless punctured to \(q-2\). For each selection outside \(E\) of sum \(t\) and length \(\ell\), the exact test was \(c_i=[-t_i]_q\), \(c_i\le A_i\), and \(\ell+\sum_i c_i=rq\). Indexed counts weight each accepted selection by its binomial multiplicities.

| Construction | Exact result |
|---|---|
| Ternary rank 4, diagonal entries \(\pm1\), puncture at \(f_4\) | At \(q=3,9,27\), respectively **3,439 of 11,664**, **1,093 of 8,503,056**, and **27,253 of 6,198,727,824** matrices lacked a body witness. The split core adds \(U=\sum e_i,\ \sum f_i-d,\ f_4+d\), with arbitrary \(d\in\langle e_1,e_2,e_3\rangle\). At \(q=3\) the minimum indexed core count was \(N_{12}=48\). At \(q=9\) every one of the **796,797** splits of failed bodies needed just one core term. At \(q=27\), \(U\) alone rescued **all 27,253**. The opposite-pair tail was never needed. |
| Dyadic rank 5, diagonal \(-1\), \(q=4\) | All **1,048,576** intact bodies contained a 20-term zero sum without the closers or triangle. Puncturing \(e_1,f_5\) left **744** failed bodies. For every one and every one of the **1,024** possible spike vectors, **one spike copy sufficed**. With all seven copies present, the minimum indexed \(N_{20}\) among these extensions was **2,132,917**. |
| Ternary rank 5, diagonal \(-1\) | At \(q=3\), exactly **one of 59,049** bodies failed: \(F=-I\). It had \(N_{15}=160\) after adding the two closers, before the triangle. |

The rank-five exclusions extend beyond those finite sweeps. For dyadic \(q\ge8\), multiply a witness for the intact reduction modulo 4 by \(q/4\): its counts are at most \(3q/4\le q-2\), so even the punctures fit.

For ternary rank five, a nonzero shear modulo 3 likewise scales. If the first nonzero shear digit occurs later, work at its first visible modulus \(9M\), writing \(F=-I+3MH\). For **all 59,048 nonzero digit matrices** \(H\), enumeration found \(x,y,z\in\{0,1,2\}^5\) with \(\sum x_i=6\), \(\sum(y_i+z_i)=11\), and \(z-y=-xH\bmod3\). Take \(F,E\) counts \(M(x+3y)+d,\ M(x+3z)+d\), where \(d=0\) for \(M=1\); otherwise subtract 3 from two positive coordinates of \(x\) to form \(d\). These counts fit the caps, have length \(45M\), and sum to zero modulo \(9M\); they scale to every higher lift. For \(F=-I\) itself, use counts \((0,q-1,q-1,2,2)\) on \(F\), \((q-1,q-2,q-2,1,1)\) on \(E\), and one \(U\).

Thus the specified triangular rank-five families are ruled out for all ternary powers and all dyadic powers \(q\ge4\), respectively. The rank-four split search is negative through \(q=27\). This supports the conjecture within the tested constructions, not for arbitrary sequences.
