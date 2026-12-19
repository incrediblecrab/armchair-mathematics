REPORT:

**No counterexample.** The length-23 sign-word hypothesis is false over \(\mathbb F_3\), but the extension-field search produced exact 46-cycles in \(D(41,q)\) and \(D(42,q)\) for each of \(q=9,27,243,2187\). Together with the reductions in the research log, this establishes the conjectured girth at \(k=41,42\) for every admissible \(q\), not the conjecture in general.

Over \(\mathbb F_3\), the run enumeration covered 126,675 composition pairs, giving 10,905 representatives after symmetry reduction. **None** had trace \(X^{23}\). The closest five had a nonzero residual of degree 3. This exhausts the sign-word hypothesis; \(q=3\) itself is outside the conjecture.

**Reproducible certificates.** Each integer label \(\sum_j a_j3^j\) denotes the field element \(\sum_j a_jt^j\), with \(a_j\in\{0,1,2\}\) and the indicated relation for \(t\). The irreducible-polynomial search found two replayed closures in each field; one half-word \(w\) per field suffices:

| \(q\) | Field relation | \(h\) | \(w=(w_1,\ldots,w_{23})\) |
|---:|---|---:|---|
| 9 | \(t^2=t+1\) | 7 | `1,4,8,5,5,3,1,5,1,6,1,6,3,4,3,7,2,8,5,4,7,2,4` |
| 27 | \(t^3=t+2\) | 16 | `1,17,21,16,17,16,15,4,21,19,21,4,13,1,6,19,24,9,24,11,11,10,16` |
| 243 | \(t^5=t+2\) | 6 | `34,17,45,174,195,150,193,173,213,151,179,9,180,46,31,227,212,65,43,15,51,171,6` |
| 2187 | \(t^7=t^2+2\) | 552 | `898,2021,1175,1561,1207,1859,1597,1044,479,24,699,856,177,1243,1938,276,621,890,2021,1422,323,1288,552` |

To replay, append \(w_1/h,hw_2,w_3/h,hw_4,\ldots,w_{23}/h\) to \(w\). Start at the zero edge, alternately increment \(l_0,r_0\) by these 46 letters, left first, and hold the opposite vertex fixed. Solve (1) in increasing coordinate order, setting \(l_1=l_2\) immediately after a left update computes \(l_2\).

In every row **both endpoints returned to zero**. At \(k=42\), the circuit had 23 distinct vertices in each part and zero violations in \(46\cdot41=1{,}886\) coordinate equations. Deleting coordinate 42 gave the same distinct counts and zero violations in \(46\cdot40=1{,}840\) equations at \(k=41\). These are simple cycles, so the paper’s lower bound makes their length 46 minimal.

The \(\mathbb F_9\) certificate also covers \(\mathbb F_{81}\) and \(\mathbb F_{729}\) by embedding. For \(q=3^d\), \(d\ge8\), the logged large-field bound applies: already at \(3^8\), \(q-22\sqrt q=4779>3346\). Thus no admissible characteristic-3 case remains at these two indices.
