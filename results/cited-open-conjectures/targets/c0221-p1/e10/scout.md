I don’t know a pre-paper result that settles any of the three tests. The strongest reduction I can identify is for **\(S_8\): the proposed extra hit can be tested in an 85-dimensional space with exact classical hit rank 84**. Thus a labeled \(85\)-minor, rather than a \(218\)-minor, could certify a counterexample. I have no such nonzero minor.

1. **\(S_8\): Specht polynomials, the Pieri rule, and graded fake degrees.** The product \(v=\Delta(A)\Delta(B)\) is a Specht polynomial of shape \(\lambda=(2,2,2,2)\): \(A\) and \(B\) are the two tableau columns. Since each \(P_{q,k}\) commutes with \(S_8\), the appended \(P_{q,1}^{9}v\) stays in that isotypic component. By the Pieri rule, \(\operatorname{Ind}_{S_4\times S_4}^{S_8}(\mathrm{sgn}\boxtimes\mathrm{sgn})\) contains \(\lambda\) exactly once. Consequently, within the separately alternating block, projecting to \(\lambda\) leaves precisely its multiplicity space. The principal-specialization hook formula gives its polynomial-ring series
   \[
   F_\lambda(t)=\frac{t^{12}}{(1-t)(1-t^2)^2(1-t^3)^2(1-t^4)^2(1-t^5)}.
   \]
   The coinvariant series is \(F_\lambda(t)\prod_{i=1}^{8}(1-t^i)\). Their degree-21 coefficients are **85 and 1**, respectively, proving the classical hit rank \(85-1=84\). Project the proposed hit columns before elimination; the ordinary character projector has denominator dividing \(8!\), so it is usable modulo 1009. A classical relation worth tracking is Newton’s \(e_9=0\) in eight variables: its power-sum expansion, multiplied by \(9!\), has coefficient \(1\) on \(p_1^9\). It explains the dependence at zero without assuming it persists for the ordered \(q\)-operators.

2. **\(G(3,4)\): Weyl’s bracket invariant theory and Plücker straightening.** At fixed column totals \(c\), the four-mark contents have a short exact basis rule. Two doubled columns give one vector \([ij]^2\); one doubled column and two singles give one vector \([ij][ik]\), with \(i\) doubled. Four singles give **two**, for example \([12][34]\) and \([13][24]\); the third pairing is removed by the Plücker relation. Multiply by \(x^{c-t}\) and retain only \(t\le c\). This gives an integral source basis without a rank computation. The transposition of the two residue-\(1\) columns gives a further exact \(+\)/\(-\) split. Unlike that transposition symmetry, mark content itself is **not** a reason to run separate kernel tests: images from different contents must be allowed to cancel.

3. **\(G(2,6)\): exterior powers and divided powers.** Let \(V_{\rm even}\) have basis \(u^{[a]}v^{[b]}\) for \(a+b\) even. The alternating first-five-column space is \(\bigwedge^5 V_{\rm even}\). On a wedge, \(D'_{q,e}\) lowers one exponent pair at a time, with coefficient \(1+q(a+b-|e|)\); reordering supplies the sign, and collisions vanish. This gives both tail matrices in the same determinant coordinates. In particular, reconstructing \(f_{(3,2)}\) directly from each tail gives the explicit necessary row
   \[
   D'_{q,(2,2)}f_{(1,0)}-D'_{q,(3,1)}f_{(0,1)}=0.
   \]
   It belongs in the joint system, not in a test of either tail alone.

A useful earlier operator precedent is **Hivert–Thiéry’s work on the rational Steenrod algebra**. For the deletion tests, the relevant simplification can be checked directly from (1.4):
\[
[D_{q,a},D_{q,b}]=q(|a|-|b|)D_{q,a+b}.
\]
Thus at the proposed nonzero test values it suffices to stack orders \(m\) and \(2m\): split any order \(km\), \(k\ge3\), into \(m+(k-1)m\) and induct. The needed scalars are nonzero modulo 1009 in these degrees. **Do not use this shortcut at \(q=0\)**; use the classical orders through \(nm\). Equal ranks at the sampled nonzero values would not prove formal equality, whereas a single rank strictly above the exact classical rank would certify formal loss.
