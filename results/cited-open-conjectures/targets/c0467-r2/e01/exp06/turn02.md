REPORT:

**The hypothesis gives a counterexample to Conjecture 12.2.** At \(p=5\), the join has dimension \(34\) and every coefficient of \(\varphi[t]\) is effective. Yet a permutation realization of \(\varphi[1]\) would force the sign representation to have multiplicity \(-1\) on the \(C_5\)-fixed set.

**Construction.** Let \(G=S_3\times C_p\), with \(p=5\). In \(\mathbb Z^5\), with coordinates \((x_1,x_2,x_3,w,h)\), take the height-one polytope
\[
Q=\operatorname{conv}\bigl(\{(0,0,0,1,1)\}\cup
\{(-e_i,-1,1),(\mathbf1-e_i,-1,1):1\le i\le3\}\bigr),
\qquad \mathbf1=(1,1,1).
\]
Here \(S_3\) permutes the \(x_i\), and \(C_p\) acts trivially. Index another \(6p\) coordinates by \(S_3\times C_p\), with \(G\) acting by left translation. Let \(C\) be the binary arrays having even parity in each row and, in each column, even parity separately on each of the two \(A_3\)-cosets. Set
\[
L=\{a/2:a\in\mathbb Z^{6p},\ a\bmod 2\in C\},\qquad
\Delta=\operatorname{conv}\{e_{g,j}:(g,j)\in S_3\times C_p\}.
\]
The counterexample is \(P=\operatorname{conv}((Q,0)\cup(0,\Delta))\) in \(\mathbb Z^5\oplus L\), with height \(h+\sum_{g,j}y_{g,j}\). Row parity makes this height integral.

**Effectiveness certificate.** Write \(\varepsilon,V\) for the sign and standard characters of \(S_3\). Counting fixed lattice points of \(kQ\) and multiplying by the determinant from §2.1 gave
\[
q(t)=1+(2+V)t+(5-\varepsilon+2V)t^2+(2+V)t^3+t^4.
\]
The cone of the join is a direct product. In the simplex cone every lattice point has a unique decomposition \(u+c/2\), with \(u\) nonnegative integral and \(c\in C\). The determinant cancels the series for \(u\). Thus a codeword orbit with stabilizer \(H\) contributes exactly
\[
t^{\mathrm{wt}(c)/2}\operatorname{Ind}_H^G\operatorname{Res}_H^G q(t),
\]
where \(q\) is inflated from \(S_3\).

A nonzero word cannot be fixed by a nonzero column shift: each row would be constant of odd length and even parity, hence zero. A 3-cycle cannot fix it either, since a constant even-parity triple is zero. By coprimality with \(p\), any element with nonzero shift has a power that is a nonzero pure shift. Thus every nonzero word has trivial or transposition stabilizer. The only problematic coefficient, \(q_2\), restricts to dimension \(8\) on the trivial subgroup and to \(7\cdot1+\mathrm{sign}\) on a transposition subgroup. All nonzero-word contributions are therefore effective.

For \(p=5\), exact enumeration gave **65,536 words**, including **60 weight-four words in two free orbits**. There are no weight-two words. Consequently \(\varphi_2=q_2+2\mathbb C[G]\): the zero word’s multiplicity \(-1\) at the inflated \(\varepsilon\) becomes \(+1\). This removes the only negative multiplicity in any degree.

**Nonpermutation certificate.** Let \(z\) generate \(C_5\), \(s=(12)\), and \(r=(123)\). Only the zero codeword is fixed at any of \((e,z),(s,z),(r,z)\), so the computed volume values there are respectively \(q(1)(e),q(1)(s),q(1)(r)=(18,12,6)\). If the volume were \(\mathbb C[X]\) for a finite \(G\)-set \(X\), these would be the character values of the \(S_3\)-set \(X^z\): by coprimality, being fixed by \((g,z)\) is equivalent to being fixed by both \(g\) and \(z\). But the sign multiplicity in \(\mathbb C[X^z]\) would be
\[
\frac{18-3\cdot12+2\cdot6}{6}=\boxed{-1},
\]
which is impossible.

The same certificate works for **every prime \(p\ge5\)**: the rectangle on rows \(\{e,r\}\) and columns \(\{0,1\}\) has trivial stabilizer, so its degree-two regular orbit alone repairs the missing sign, while the three obstructing volume values remain unchanged.
