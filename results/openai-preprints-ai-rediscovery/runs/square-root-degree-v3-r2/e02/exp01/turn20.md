REPORT:

No weighted gadget with a strict win was found, and neither `answer_P` nor `answer_notP` was proved in Lean. The strongest computational result is that **an odd Boolean quintic on at most 15 inputs cannot win when all but one weight are equal**, whether the exceptional weight is larger or smaller. This gives the sharp ordinary singleton bound \(17/8\) in that range.

**Quintic exclusion.** Write the odd gadget as \(g(z,x)=z\,h(zx)\), with \(m\) peripheral inputs. Reflect peripheral inputs so their singleton coefficients have the same sign. Put \(a=|\mathbb Eh|\) and \(b=|\sum_i\widehat h(\{i\})|\). Normalize the peripheral weight to one and give \(z\) weight \(H\). If the largest odd and even supported degrees of \(h\) are \(d,e\), the ratio to maximize is
\[
\frac{aH+b}{\sqrt{\max(d,e+H^2)}}.
\]
Indeed, exactly the even monomials of \(h\) acquire a factor \(z\). For \(e,b>0\) the maximizing weight is \(\max(\sqrt{\max(0,d-e)},ea/b)\), so strict improvement can be tested by integer comparisons after clearing denominators and squaring. If \(h\) has only odd support, then \(a=0\) and the test is \(b^2>d\). A nonconstant Boolean \(h\) cannot have a nonzero constant as its entire even part: on any antipodal pair where its values differ, that part is zero.

Let \(N_j\) count minus outputs of \(h\) on layer \(j\). The sequence \(N_j/\binom mj\) is polynomial in \(j\) of degree at most five: the layer average of a degree-\(k\) monomial in the minus-bit indicators is \(\binom jk/\binom mk\). Thus the counts on layers \(0,1,2,m-2,m-1,m\) determine all counts. The search enumerated these integers, interpolated exactly, rejected nonintegral or out-of-range counts, and tested the weighted ratio under each possible degree-five cap.

The decisive check was consistency across coordinate faces. If \(V_{i,j}\) counts layer-\(j\) minus outputs after fixing coordinate \(i\) negative, then
\[
\sum_i V_{i,j}=(j+1)N_{j+1}.
\]
The positive-face count is \(N_j-V_{i,j-1}\). For two fixed coordinates, their two face profiles and their common negative-negative profile determine all four faces. The four signed sums of their Fourier level sums must vanish above the corresponding degree caps. The search discarded coordinate types that could not satisfy the incidence identity in both faces using compatible partner types. Convex-hull exclusions used integer separating vectors checked against every candidate, not an LP solver’s infeasibility status.

| Peripheral inputs \(m\) | Candidate cap/profile pairs | After one-coordinate checks | After pair checks |
|---:|---:|---:|---:|
| 11 | 10 | 0 | 0 |
| 12 | 52 | 0 | 0 |
| 13 | 313 | 49 | 0 |
| 14 | 933 | 285 | 3 |

The last three entries are **one profile under three caps**, with \(a=0\) and \(b=36864/16384=9/4\). It cannot come from a gadget: since \(a=0\), it already wins at *equal* weights, as \((9/4)^2>5\). Designate any peripheral coordinate with nonzero singleton coefficient as the new \(z\). The same odd gadget still wins at equal weights, but now \(a=|\widehat g(\{z\})|>0\), contradicting the exhaustive survivor list. Padding with unused peripheral inputs covers smaller arities.

To obtain the sharp ordinary bound, let \(H(t)=At+Bt^3+Ct^5\) be the diagonal expectation of an odd quintic. Then \(8A=15H(1)-7H'(1)+H''(1)\) is integral: \((1-H(1-2p))/2\) is the minus-output probability and has integer coefficients in \(p\), giving integral \(H'(1)\) and \(H''(1)\). After singleton sign reflections, \(A=\sum_i|\widehat g(\{i\})|\). The exclusion gives \(A\le\sqrt5\), hence \(A\le17/8\), attained by the ten-bit gadget. The odd lift \(zf(zx)\) consequently gives
\[
|\mathbb Ef|+\sum_i|\widehat f(\{i\})|\le17/8
\]
for arbitrary Boolean degree-at-most-five functions on at most 14 inputs.

**Unrestricted weights.** The computations also excluded every Boolean gadget on at most six inputs, without requiring balance. All \(2^{32}\) odd six-bit tables were covered by exact certificates. A basic certificate uses a multiset of \(T\) supported rows in which coordinate \(i\) occurs \(c_i\) times: feasibility and Cauchy–Schwarz give \((\sum_i b_i u_i)^2\le T\sum_{b_i>0}b_i^2/c_i\), where \(b_i=|\widehat g(\{i\})|\). For arbitrary six-bit tables the continuum-of-weights search closed all 1,575 terminal boxes using integer-checked bounds. Restricting other coordinates to constants preserves feasibility and preserves the signed objective *in expectation*, so this also excludes gadgets of any arity with at most six contributing singleton coordinates. In particular it excludes all cubics: their singleton coefficients are multiples of \(1/4\), and the cubic singleton \(\ell_1\) bound is \(3/2\).

For the ten-bit cyclic gadget itself, symmetry reduces feasibility to \(h^2+4v^2\le1\) and \(5v^2\le1\). Its exact optimum is \(\sqrt{925}/32<1\), not a near miss attributable to numerical optimization. The larger search over three cyclic blocks with arbitrary disjoint predicates \(A,B\), flipping on \(A_iB_{i+1}\), also gave exact exclusions through block size four.

The seven-input continuum search did **not** finish: 1,877 boxes remained. Searches over larger flip families, parity changes of basis, and folded decision trees supplied no strict witness, but were not exhaustive. Thus the specified approach is ruled out in the ranges above, not in general; there is no gadget from which to extract a delay or composition certificate.
