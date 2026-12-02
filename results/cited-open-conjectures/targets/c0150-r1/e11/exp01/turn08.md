REPORT:

**No counterexample.** The fused-edge switch cannot produce a collision from pieces of unequal orders. For equal piece order \(a\le23\), every pair of inequivalent rooted pieces was separated exactly. A counterexample from this switch would therefore need \(a\ge24\), giving two trees on at least 144 vertices. The computation also extends the exhaustive verification of Conjecture 2.11 from 21 to **23 vertices**, but does not prove it in general.

**Product test.** With the hanging edge forced monochromatic, inclusion–exclusion on the four chain edges gave the same 12 signed monomials on both sides, including all internal gadget colorings. Thus the full switch difference is exactly
\[
S_BS_{C(ABAAB)}-S_AS_{C(BABBA)}.
\]
In the requested range \(2\le a,b\le9,\ a+b\ge8\), all **117,346** unordered pairs of distinct rooted types had nonzero difference at \(q=3\bmod 167772161\). The product of their squared differences was **23121215** modulo that prime. The 482 identical-rooted diagonals give isomorphic trees.

**Why unequal orders are ruled out at every size.** Take \(a<b\) and \(r=2a+3b\). Only the longer chain, \(C(BABBA)\), can have an \(r\)-vertex component, and only when all its edges are selected. At \(\zeta=e^{2\pi i/r}\), the switch difference multiplied by \(1-q^r\) therefore equals \((-1)^rS_A(\zeta)\). This is nonzero: writing \(p_1=(1-\zeta)^{-1}\) and \(\theta=\pi/r\), an inclusion–exclusion term with \(m\) selected edges, divided by \(p_1^a\), is
\[
i^m(2\sin\theta)^m\prod_C\frac{\sin\theta}{\sin(|C|\theta)}.
\]
For \(r\ge4a\) and \(m>0\), the product is at most \(1/(2\cos\theta)<4/7\), since some component has size at least two. Only even \(m\) can lower the real part. Summing their magnitude bounds gives
\[
\Re(S_A/p_1^a)\ \ge\
1-\frac47\frac{(11/7)^2}{2(1-(11/7)^2/12)}
=\frac{365}{3269}>0.
\]
Here \(r>5a\), so the bound applies.

**Equal orders.** At a primitive \(5a\)-th root, the scaled difference is \((-1)^{5a-1}(S_B-S_A)\). For distinct underlying free trees, all \(N_T(16)\bmod\Phi_{5a}(16)\) were distinct within each order through 19. For orders 20–23, two exact finite-field evaluations of \(S_T\) at primitive \(5a\)-th roots gave the following exhaustive results:

| \(a\) | Free trees | First \((p,\zeta)\) | Second \((p,\zeta)\) | Repeated joint signatures |
|---:|---:|---:|---:|---:|
| 20 | 823,065 | (300000901, 221362356) | (500000101, 111832104) | 0 |
| 21 | 2,144,505 | (300000541, 30277357) | (500000551, 447771784) | 0 |
| 22 | 5,623,756 | (300000031, 15791635) | (500000491, 107450943) | 0 |
| 23 | 14,828,074 | (300001421, 251604801) | (500000681, 389747040) | 0 |

All piece denominators are invertible at these roots, so unequal signatures certify unequal **stable** specializations, not just unequal finite-color truncations. Different tree orders are already separated by the pole order at \(q=1\).

For **different rootings of the same free tree**, the \(5a\)-test necessarily ties. After cancelling the common factor \(S_A=S_B\), a lower pole with \(4a<r<5a\) separated every one of the **3,562,923,097** inequivalent-root pairs through piece order 23. Even a recursive example deliberately delaying the discrepancy did not survive: starting with the center and end rootings of \(P_3\), repeatedly join the two rooted copies by an edge and take its endpoints as the next two roots. After six doublings the switch trees have order 1152. All 190 pole tests from \(r=960\) down to \(771\) tie, but at \(r=770\), \(p=1000231\), \(\zeta=12236\), the full scaled difference is **15756** modulo \(p\). The switch can delay a discrepancy substantially; the evidence is against its eliminating one.
