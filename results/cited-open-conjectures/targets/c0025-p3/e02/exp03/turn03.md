REPORT:

**Neither endpoint parabolic of split \(F_4(2^f)\) gives a counterexample.** The minimum over all \(f\ge1\) occurs at \(q=2\): it is \(676499/1461915\), exceeding \(89/325\) by \(1380796/7309575\). The characteristic-two automorphism exchanges \(P_1\) and \(P_4\), so the two actions are counted once. This rules out the tested family, not a counterexample to Question 2.24 elsewhere.

| \(q\) | Exact derangement proportion on \(F_4(q)/P_1\) |
|---:|---:|
| 2 | \(676499/1461915\) |
| 4 | \(58600412465722/100054025437275\) |
| 8 | \(112184846721614281039/176227570824154441605\) |
| 16 | \(202484120981982186767561578726/306489726782273789649486748611\) |
| 32 | \(22538490857818711783864243498888324/33505475100004516881993430786201125\) |
| 64 | \(9670178468138817164634686844755833479061016/14246962534812348538720813273189484878806375\) |

**Class certificate at \(q=2\).** An independent enumeration of the semisimple classes found that the endpoint Levi meets 8 of 16. Resolving the other eight by their commuting unipotent classes gives the following 12 missed classes, listed as \((\text{element order},|C_G(g)|)\), with multiplicity:
\[
(7,1176),\ (9,54),\ (13,13),\ (14,56),\ (15,90),\
2(17,17),\ (18,18),\ 2(21,21),\ (28,28),\ (30,30).
\]
Each contributes \(|G|/|C_G(g)|\) derangements. Their sizes sum to \(D=1532218929315840\) out of \(|G|=3311126603366400\), giving \(325D-89|G|=203280884328038400>0\).

**How the sweep was counted.** An element \(su\) in Jordan decomposition fixes a parabolic coset exactly when its semisimple part \(s\) does: if \(s\) lies in a rational Levi, its centralizer intersects the parabolic in a subgroup containing a Sylow 2-subgroup of the finite centralizer, so a centralizer conjugate of \(u\) lies there too. In \(W(F_4)\), the union \(V\) of conjugates of \(\langle s_2,s_3,s_4\rangle\) contains 363 of 1152 elements. For each remaining Weyl class representative \(w\), the computation counted points of \(T_w=\ker(qw-I)\) outside every \(T_v\), \(v\in V\). On \(T_w\), membership in \(T_v\) imposes \((v-w)x=0\) modulo the coroot lattice, since \(T_w\) has odd order. Inclusion–exclusion merged identical intersections by Hermite normal form; the surviving proportion was weighted by \(|w^W|/1152\).

**Larger fields.** The six measured values increase, and the limiting proportion is \(789/1152=263/384\). For \(w\notin V\), every regular point of \(T_w\) contributes. Each of the 24 positive-root kernels occupies at most \(3/[2(q-1)]\) of \(T_w\): if a root character \(\alpha\) has order \(n\) there, then \(n\alpha=(qw-I)^t\lambda\) for a nonzero character-lattice vector \(\lambda\), so \(n\|\alpha\|\ge(q-1)\|\lambda\|\); the longest root is only \(\sqrt2\) times the shortest lattice-vector length. Thus for every \(q\ge128\),
\[
\delta\ \ge\ \frac{263}{384}\left(1-\frac{36}{q-1}\right)
\ \ge\ \frac{23933}{48768}
\ >\ \frac{676499}{1461915}.
\]
This excludes a later dip below the \(q=2\) value without assuming monotonicity.
