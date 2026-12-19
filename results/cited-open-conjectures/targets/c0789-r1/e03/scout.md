**I know of no counterexample for \(s>3\).** The small cases can be checked exactly: in \(C_8\), take the translates of \(\{0,1,3\}\); in \(C_{14}\), take the translates of \(\{0,1,4,6\}\). Their ordered off-diagonal differences cover every element except zero and the involution exactly once. These give \(s=2,3\). For \(s=4\), restrict the incidence matrix to differences of antipodal mates. The resulting integer signed matrix \(W\) has order \(11\) and satisfies \(WW^\top=5I\), which would give \(\det(W)^2=5^{11}\), impossible.

The classical literature leads I would use are Dembowski’s *Finite Geometries*, the finite-field construction of mutually orthogonal Latin squares, and Elliott and Butson’s work on relative difference sets. The bounds below are deductions from those techniques and the proposed hypotheses, not results I attribute to those sources.

**1. \(s=15\): the affine-square restriction allows at most 75 factors, short of 105.** The useful finite-geometric object is a line in \(PG(3,2)\): it records the three nonzero directions of an affine plane. In one proposed factor, the four direction lines are distinct, since two cycles on parallel planes would use a common direction. They intersect pairwise, since affine planes with complementary direction spaces cannot be disjoint. Pairwise intersecting projective lines are concurrent or coplanar. The coplanar case is impossible: the four affine planes would lie in just two cosets of one 3-space, and two nonparallel planes in the same coset intersect. Thus each factor has a unique common direction \(d\).

Quotient by \(\langle d\rangle\). A factor now gives a perfect matching on eight vertices. Mark a matching edge if its square uses direction \(d\); at most one edge is marked. Two factors with the same \(d\) must share a matching edge: otherwise their only shared original edges could be \(d\)-edges at common endpoints of their marked edges, giving at most one, not the required two. On a shared matching edge at least one factor must be marked, since the square omitting \(d\) is unique and repeating it would give four shared edges. Each mark can witness a meeting with at most two other factors, because its plane has only three cycles. Hence \(m\) factors with axis \(d\) satisfy \(\binom m2\le 2m\), so \(m\le5\). There are 15 axes. This rules out the proposed 15 orbits **before signing**, without ruling out other \(s=15\) designs.

**2. \(s=17\): the specified charts cannot give even a three-position clique.** The key is that \(7\equiv-8\pmod{15}\). On \(\mathbb F_{16}^\times\), the seventh power is reciprocal followed by Frobenius. Frobenius merely changes the affine coefficient. Thus every chart is an ordinary projective coordinate with some pole \(p\), except that the deleted label \(i\) and \(p\) are interchanged. For \(e=1\), \(p=i\); for \(e=7\), \(p\) is the zero of \(h_i+t\). Away from these exceptional labels, including at the output, the operation is an ordinary affine mean.

Two compatible charts must have the **same pole**. Otherwise normalize their poles to \(\infty,0\). On inputs \(x,rx\) the ratio of their two outputs is
\[
\frac{(1-a+ar)((1-b)r+b)}r.
\]
It is unchanged by \(r\mapsto c/r\), where \(c=(1-a)b/[a(1-b)]\). Choose two distinct ratios exchanged by this involution, avoiding \(1\) and the two numerator roots. This is possible among 15 nonzero elements. Scale the two input pairs to make their first outputs equal; their second outputs then agree too. A further common scaling avoids both deleted labels in all four inputs and both outputs: at most \(6\cdot2=12\) of 15 scalings are forbidden. This gives a repeated output pair in genuine interior cells.

With a common pole at \(\infty\), equal coefficients already repeat output pairs. For distinct coefficients \(a,b\), choose the first deleted label \(i\) finite. The exceptional row at inputs \((i,i+t)\) gives outputs \((i+t,i+bt)\) for generic \(t\). The ordinary affine means give those *same* outputs at \((i+mt,i+nt)\), where
\[
m=\frac{b(a-1)}{a-b},\qquad n=\frac{ab+1}{a-b}.
\]
If \(ab\ne1\), both are nonzero and distinct. Choose \(t\ne0\) so the second deleted label is avoided by both ordinary inputs and outputs; at most four values are forbidden. This is another repeated pair. Consequently compatible coefficients must be distinct reciprocals, which is impossible pairwise on three positions. This excludes the specified exponents, **not** independently chosen charts in general.

**3. \(s=24\): relative-difference-set projection forces the negative layer sizes.** This is a relative \((301,2,25,1)\) difference-set search. Let \(p_i,n_i\) be the positive and negative counts in layer \(i\), and set \(M(T)=\sum_i(p_i-n_i)T^i\). Projecting the required histogram onto \(C_7\) with the sign character gives the exact identity
\[
M(T)M(T^{-1})=25\qquad\bmod (T^7-1).
\]
Modulo 5, \(M(T^{-1})=M(T)^{125}\), since \(125\equiv-1\pmod7\). The ring \(\mathbb F_5[T]/(T^7-1)\) has no nonzero nilpotents, so every \(p_i-n_i\) is divisible by 5. Their squares sum to 25 and their sum is 5. Exactly one difference is therefore \(+5\), and only layer 0 has enough positive marks. The negative counts are forced to be **\((1,2,2,1,2,1,1)\)**. Moreover, the three negative pairs must use precisely the three undirected within-layer gaps left unused by the positives. Both conditions can be imposed before exact cover.

I do not know a pre-existing construction supplying the 25 marks, and this projection does not prove nonexistence. Of the three specified searches, the third remains unresolved; none supplies a certificate against Payne’s conjecture.
