REPORT:

**No counterexample among the 240 labeled lifts.** Every dual Chow polynomial had ten distinct, strictly negative zeros. The pentagonal prism (\(s=1\)) produced 16 distinct polynomials from 120 gain choices; the Petersen graph (\(s=2\)) produced 10 from 120, with no polynomial shared between hosts.

For each lift, I computed all \(2^{15}\) subset ranks by counting supported words in its 16-word binary kernel, extracted the flats, and applied Propositions 4.6–4.7. In every case \(Q=H^*/\gcd(H^*,(H^*)')\) had degree 10, with exact Sturm variations
\[
(V(-\infty),V(0),V(+\infty))=(10,0,0).
\]

For the gain rows `110000` and `001100`, read left to right on \(a_4a_0,b_0b_s,\ldots,b_4b_{4+s}\) modulo 5 and zero on the tree, the exact polynomials are given below by \(h_i=[x^i]H^*\), with \(h_{10-i}=h_i\).

| \(s\) | \(h_0\) | \(h_1\) | \(h_2\) | \(h_3\) | \(h_4\) | \(h_5\) |
|---|---:|---:|---:|---:|---:|---:|
| 1 | 234 | 282759 | 15855478 | 193370033 | 780655533 | 1224886241 |
| 2 | 371 | 458151 | 25414143 | 306600483 | 1229252643 | 1924266138 |

There is also a **common root-separation certificate**: all 26 gamma quintics have signs \((-,+,-,+,-,+)\) at \((-\infty,-1,-1/2,-1/8,-1/64,0)\), respectively. Thus every quintic has exactly one root in each of the same five disjoint intervals. The equal-gain rim circuit does not produce a root collision on either host. This rules out H3 as stated and supports, but does not prove, Conjecture 7.3.
