REPORT:

**\(E_6(2)\) on the 139,503 cosets of \(P_1\) is not a counterexample.** The action has exactly \(86,510,961,089,572,346,265,600\) derangements out of \(214,841,575,522,005,575,270,400\) elements. Thus
\[
\delta=\frac{109708076}{272449359},
\qquad
\delta-\frac{89}{325}=\frac{67497821}{523941075}>0.
\]
This rules out the proposed action, not the possibility of a counterexample elsewhere.

**Exact certificate.** Of the 64 ambient semisimple classes, the 32 semisimple classes of the \(D_5\) Levi meet 28 distinct ambient classes, leaving 36 missed. The table gives all 36: each listed exponent \(k\) denotes one class with torus parameter \(kv/d\bmod\mathbb Z^6\), in simple-coroot coordinates with diagram edges \(1\!-\!3,3\!-\!4,4\!-\!5,5\!-\!6,2\!-\!4\).

| Order \(d\) | Numerator \(v\) | Exponents \(k\) | Centralizer order | Combined weight |
|---:|---|---|---:|---:|
| 7 | (0,1,1,0,2,4) | 1 | 8,232 | \(8/1029\) |
| 7 | (1,0,2,4,1,3) | 1,3 | 1,479,389,184 | \(8192/361179\) |
| 9 | (0,1,1,0,2,5) | 1 | 378 | \(2/189\) |
| 13 | (0,1,1,0,3,7) | 1 | 91 | \(1/91\) |
| 21 | (0,1,1,4,7,12) | 1 | 147 | \(1/147\) |
| 21 | (1,0,3,7,2,10) | 1,5 | 4,536 | \(16/567\) |
| 21 | (1,0,9,6,3,12) | 1,5 | 10,584 | \(16/1323\) |
| 63 | (1,0,3,7,15,31) | 1,5,11,13,23,31 | 378 | \(4/63\) |
| 73 | (1,7,5,20,57,26) | 1,3,5,9,11,13,17,25 | 73 | \(8/73\) |
| 91 | (1,6,9,3,19,45) | 1,3,9,11,17,19 | 91 | \(6/91\) |
| 93 | (1,7,5,20,67,31) | 1,5,7,11,17,23 | 93 | \(2/31\) |

The weights count **all** derangements, including mixed elements. An element \(g=su\) fixes a coset exactly when it is conjugate into \(P_1\). This requires its semisimple part \(s\) to be conjugate into the Levi. Conversely, once \(s\) lies in the Levi, its connected algebraic centralizer intersects \(P_1\) in a rational parabolic. That parabolic contains a Sylow 2-subgroup of \(C=C_G(s)\) up to \(C\)-conjugacy, so \(u\) can be conjugated into it without moving \(s\). Hence each missed semisimple class contributes exactly \(|C|_2^2/|C|\), and each marked class contributes zero to \(\delta\).

For verification, I enumerated \(\ker(2w-I)\) on \((\mathbb Q/\mathbb Z)^6\) for each of the 25 ambient and 18 Levi Weyl conjugacy classes, identifying parameters by their ambient Weyl orbits. Independently of the centralizer-order calculation, assigning each point of \(T_w=\ker(2w-I)\) weight \(1/(|C_W(w)|\,|T_w|)\) reproduced **every one of the 64 class weights**. They sum to exactly \(1\); the missed weights in the table sum to the stated \(\delta\).
