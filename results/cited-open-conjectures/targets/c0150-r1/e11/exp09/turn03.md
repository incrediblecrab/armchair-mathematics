REPORT:

**Neither mask pair gives a counterexample.** The quarter messages differ for both the 431- and 831-vertex proposals. In fact, the quarter test rules out every nonisomorphic \(XX|YY\) versus \(XY|XY\) pair, not just the gadgets tested here.

Write \(F_R(z)=S_R-B_R(z)\). The table gives the **first differing coefficient** of \([z^0]F_X=S_X\) and \([z^0]F_Y=S_Y\), as `(weight, X count, Y count)`. These are integer counts of stable proper colorings, not modular residues.

| Quarter masks and tip attachment | 3-vertex tips | 6-vertex tips | 25-vertex tips |
|---|---:|---:|---:|
| `1100 / 1010`, attach by an edge to the retained leaf | (9, 19, 16) | (13, 3, 0) | **(47, 8928, 8160)** |
| `0xc0 / 0x88`, replace the leaf by the tip root | (14, 2, 0) | (22, 2, 0) | **(86, 10496, 2304)** |

To reproduce the tips, let \(C,E\) be \(P_3\) rooted at its center and end. Let \(g(U,V)\) join the roots by an edge, retaining the root of \(U\), and let \(J(U,V)\) put a new root above both. The three ordered tip pairs are \((C,E)\), then \((a,b)=(g(C,E),g(E,C))\), then \((J(g(a,a),g(b,b)),J(g(b,a),g(a,b)))\). A `1` selects the first tip. The last column uses quarters of orders 107 and 207, respectively.

Across both masks and both attachment conventions, **all 3,384 comparisons** also differed in \([z^0]F\) at \(q=1/2\) modulo \(998244353\). This covers every ordered pair of distinct equal-order rooted tips through order 6 and every indicated 25-vertex lift of an order-6 pair.

**Why the whole construction is excluded.** The coloring recurrence gives \(B_R=z\prod_U F_U\) over the root’s children, and \(S_R=L(B_R)\) with \(L(z^j)=(1-q^j)^{-1}\). For \(n=|R|\), the leading coefficient of \(F_R\) is \((-1)^n\). Its nonconstant coefficients are regular at \(\Phi_n(q)\), since they come from smaller branches. Its constant coefficient \(S_R\) has a simple pole there: only the top term of \(B_R\) contributes a pole, namely \((-1)^{n-1}/(1-q^n)\). Consequently \(z^nF_R(1/z)/S_R\) is Eisenstein at \(\Phi_n\): every nonleading coefficient vanishes there, and the constant coefficient vanishes to order exactly one. Thus \(F_R\) is irreducible over \(\mathbb Q(q)\). Unique factorization of \((F_R(0)-F_R(z))/z=\prod_U F_U(z)\), with leading signs fixed, recovers the child messages and hence the rooted tree inductively.

For fixed central color \(c\) and real \(0<q<1\), the host difference is a Cauchy–Schwarz determinant on the two vectors \(F_X(q^j),F_Y(q^j)\), with positive weights \(q^j\) for \(j\ne c\). Equality requires proportionality on infinitely many \(q^j\), hence proportionality as polynomials in \(z\). Their degrees and leading signs then force equality. Distinct rooted quarters have distinct messages, so for generic real \(q\) the determinant is strictly positive and summing over \(c\) cannot cancel it. Identical rooted quarters instead give isomorphic hosts. This settles the proposed construction, not Conjecture 2.11 in general.
