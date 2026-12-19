**None of the six proposed actions is a counterexample.** In each case, a subset of the derangements already has exact mass strictly greater than \(89/325\). These are lower bounds, not asserted values of \(\delta\); they exclude the proposed parameters without settling Question 2.24.

**1. Projective involutions: use Wall’s classical-group conjugacy classes.** The relevant reference is G. E. Wall, *On the conjugacy classes in the unitary, symplectic and orthogonal groups* (1963). The key is to rule out **both** ways a lift \(g\) can fix a point: it must commute or anticommute with some conjugate of \(J\). Anticommutation requires \(g\) and \(-g\) to be conjugate.

| Action | Disjoint derangement masses | Exact lower bound |
|---|---:|---:|
| \(\operatorname{PSp}_6(3)\) on the projective involutions specified | Paired irreducible cubics; irreducible quartic block | \(4/26+2/10=23/65\) |
| \(\operatorname{PSp}_4(7)\) on the projective involutions specified | Irreducible quartics; mixed split and nonsplit quadratic blocks | \(12/50+6/48=73/200\) |

For the first row, the order-\(26\) torus has \(24\) noncentral elements, in packets of six under Frobenius and inversion. The order-\(10\) quartic torus has eight noncentral elements in packets of four; its complementary symplectic plane is unrestricted, so its class masses sum to a factor of one. In either family the displayed block centralizer has no element of order four, ruling out a commuting \(J\). Negation changes the eigenvalue order on that block from odd to twice odd or conversely, ruling out anticommutation. The same argument gives the \(12/50\) quartic contribution at \(q=7\).

For the remaining \(6/48\), choose one of the two noncentral split inverse pairs in \(\mathbf F_7^\times\) and one of the three noncentral inverse pairs in the norm-one group of order eight. Each class has centralizer \(6\cdot8\). A commuting \(J\) cannot square to \(-I\) on a one-dimensional split eigenspace, and negation exchanges the two possible split pairs rather than preserving the chosen one. Thus this count uses the **full** projective stabilizer.

**2. Fully deleted modules: look for forbidden eigenvalues rather than fusing all alternating-group classes.** On a binary permutation module, an eigenvalue order divides a cycle length; passage to a subquotient cannot introduce a new eigenvalue. Thus an eigenvalue of order \(r>n\) certifies a derangement on \(\Omega/A_n\), even when \(A_n\) contains elements whose *group order* is divisible by \(r\).

Here are disjoint contributions within each column, obtained from Wall’s semisimple orthogonal blocks:

| Eigenvalue order | Orthogonal block | Number of block classes | Block centralizer order | \(\Omega^-_{10}(2)/A_{12}\) mass | \(\Omega^+_{14}(2)/A_{16}\) mass |
|---:|---:|---:|---:|---:|---:|
| 15 | \(8^+\) | 1 | 15 | \(1/15\) | — |
| 17 | \(8^-\) | 2 | 17 | \(2/17\) | \(2/17\) |
| 33 | \(10^-\) | 2 | 33 | \(4/33\) | \(2/33\) |
| 127 | \(14^+\) | 9 | 127 | — | \(18/127\) |

The block counts are primitive eigenvalues modulo Frobenius and inversion. For example, \(2^5=-1\bmod 33\), giving \(\varphi(33)/10=2\) self-reciprocal classes; modulo \(127\), Frobenius has order seven and does not contain inversion, giving \(126/14=9\) reciprocal pairs. For a block with centralizer order \(c\), the mass per class in \(\Omega\) is \(2/c\) if it fills the space and \(1/c\) otherwise: in the latter case exactly half the orthogonal complement group has the required Dickson invariant. The indicated blocks are unique when present and too large to coexist. **Both column sums exceed \(89/325\).**

**3. The \({}^2E_6\) parabolic: average over rational tori.** The useful references are Carter, *Conjugacy classes in the Weyl group* (1972); Springer, *Regular elements of finite reflection groups* (1974); and Carter, *Finite Groups of Lie Type* (1985). This approach counts nonregular semisimple parts too.

In the simply connected cover, let \(X\) consist of elements whose order is divisible by at least one of the three primes in the applicable column below. None divides the node-2 parabolic order: they are different from the defining characteristic and absent from the \({}^2A_5\) Levi and its central torus. Thus \(X\) consists of derangements. The graph twist identifies the Weyl coset with \(-W(E_6)\); three regular Weyl classes suffice, with \(\Phi_i\) denoting the cyclotomic polynomial.

| Order of \(w\) | \(\lvert C_W(w)\rvert\) | Torus order for \(-w\) | Prime at \(q=2\) | Prime at \(q=3\) |
|---:|---:|---|---:|---:|
| 8 | 8 | \((q^2-1)\Phi_8(q)\) | 17 | 41 |
| 9 | 9 | \(\Phi_{18}(q)\) | 19 | 37 |
| 12 | 12 | \(\Phi_{12}(q)\Phi_6(q)\) | 13 | 73 |

The exact torus-average identity weights each torus fraction by \(1/|C_W(w)|\). Indeed, for each semisimple \(s\), the number of rational maximal tori containing \(s\) and the number of unipotents in its connected centralizer are both \(|C_G(s)|_p^2\). This is why the calculation is **not** restricted to regular elements. Each displayed prime \(r\) divides its torus order exactly once, so a fraction \(1-1/r\) of that torus qualifies. Keeping just these three nonnegative summands gives
\[
\delta_{q=2}\ \ge\ \frac{2}{17}+\frac{2}{19}+\frac1{13}
\ >\ \frac{89}{325},\qquad
\delta_{q=3}\ \ge\ \frac5{41}+\frac4{37}+\frac6{73}
\ >\ \frac{89}{325}.
\]
The center fixes every parabolic coset, so these bounds pass unchanged to the simple quotients.
