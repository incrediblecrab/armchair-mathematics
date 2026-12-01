REPORT:

**No counterexample occurs in H3.** All 208 symmetry-reduced instances have rank 12, and every dual Chow polynomial has **11 simple negative zeros**. This exhausts the specified family and supports Conjecture 7.3 without proving it.

For each contracted triple and field, I tested all 52 simultaneous-dihedral placement representatives. The two projected projective-plane cores each had rank 6 over \(\mathbb F_2\) and 7 over \(\mathbb F_3\); their union had ranks 10 and 11, respectively. I enumerated flats from all \(2^{16}\) subset ranks. Theorem 4.9, evaluated by counting labeled chains with isolated nonfinal ascents, agreed coefficient-for-coefficient with the independent subflat recursion of Propositions 4.6–4.7.

**Exact root certificate.** There were six distinct gamma polynomials per field, twelve in total. Every \(g\) had degree and square-free degree 5, with Sturm variations \(V(-\infty)=5\) and \(V(0)=0\). In fact, all twelve \(g(-t)\) had alternating signs \(+,-,+,-,+,-\) at
\[
t=0,\quad 1/72,\quad 1/12,\quad 1/3,\quad 1,\quad +\infty.
\]
Thus the same cuts separate the five negative gamma roots in every case. In \(H^*(x)=(1+x)^{11}g(x/(1+x)^2)\), those roots lift to five negative reciprocal pairs, with one additional simple root at \(-1\).

**The characteristic effect depends on placement, not just face counts.** Let \(J\) be the pair of indices used for the faces \(\{u,v,j\}\). Across both contractions and every choice of the two consecutive-triple faces, the pentagon distance between the indices in \(J\) determined the entire field difference. Coefficients ascend:

| Distance in \(J\) | \(g_{\mathbb F_3}-g_{\mathbb F_2}\) |
|---|---|
| 1 | \((25,75146,6328702,80422716,210656794,90699340)\) |
| 2 | \((33,98634,8140430,101882408,263598648,112344278)\) |

For example, fixing \(C=\{0,1,2\}\) and consecutive-triple centers \(I=\{0,1\}\), the choice \(J=\{0,1\}\) gives \(g_{\mathbb F_2}=(196,483610,38937260,491806681,1298738765,567608818)\). Moving just one coupling face to make \(J=\{0,2\}\) switches the field correction from the first row to the second. The proposed interaction is real, but neither placement comes close enough to break the common root separation.
