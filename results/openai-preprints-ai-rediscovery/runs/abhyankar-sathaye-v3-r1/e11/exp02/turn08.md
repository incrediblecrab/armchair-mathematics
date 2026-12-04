REPORT:

Neither `answer_P` nor `answer_notP` is proved. **Dividing a lift by a repeated mixed factor repairs the proposed nonbirational chart. But another nonbirational chart, also with \(F=z\), has no generic-curve units outside the base field.** Thus such division is useful when available, but it cannot be a universal first step for an arbitrary section.

**The repeated-factor repair.** Put \(A=\mathbb C[s,t]\), \(R=\mathbb C[x,y,z]\), \(h=t-s^2\), and \(D=1+zy^2\). The quotient map in these parameters is \(\rho(x,y,z)=(s,h,0)\). For the proposed section \(b\),
\[
b(h)=yD^2,\qquad \rho(D)=1.
\]
Over \(K=\mathbb C(s,t)\), the equation \(yD^2=h\) makes \(D\) invertible. The generic section ring is exactly \(K[U,U^{-1}]\): the inverse substitutions are
\[
U=D,\qquad y=hU^{-2},\qquad z=(U-1)U^4/h^2.
\]
Indeed, the latter two formulas give \(1+zy^2=U\) and \(yU^2=h\); conversely, these identities recover \(y,z\) from \(D\). The old chart is not birational: \(z=Z(U)\) has degree five, so an identity \(U p(Z(U))=q(Z(U))\) with \(p\ne0\) would give \(1+5\deg p=5\deg q\).

The repair is exact: keep \(b'(s)=x\) and set \(b'(t)=x^2+y\). Then \(b'(h)=y=b(h)/D^2\), \(\rho b'=\mathrm{id}\), and \(b'(A)[z]=R\). In fact, for every \(e\ge1\),
\[
b^{-1}\bigl((D^e)\bigr)=\bigl(h^{\lceil e/2\rceil}\bigr).
\]
To see this, \(R/(D)=\mathbb C[x,y,y^{-1}]\) by substituting \(z=-y^{-2}\), so \(D\) is prime. Write any nonzero \(a\in A\) as \(h^j g\) with \(g(s,s^2)\ne0\). Modulo \(D\), \(b(g)=g(x,x^2)\ne0\) and \(y\) is a unit. Thus the exact exponent of \(D\) in \(b(a)\) is \(2j\). In particular, \(D^3\) cannot divide the lift of **any** target coordinate: its contraction is \((h^2)\), which contains no irreducible element.

**General unit-group description.** For polynomial rings \(A,R\) over \(\mathbb C\) with \(\rho b=\mathrm{id}\), put \(K=\operatorname{Frac}(A)\) and \(S=b(A\setminus\{0\})\). Let \(\mathcal E\) consist of the irreducibles \(D\in R\) that divide some element of \(S\) and satisfy \(\rho D=1\). Then
\[
(S^{-1}R)^\times \;\cong\; K^\times \times \bigoplus_{D\in\mathcal E}\mathbb Z,
\]
with each displayed generator represented by \(D\) itself.

Here is why multiplicities do not obstruct the description. For an irreducible \(a\in A\), factor \(b(a)\) in \(R\) and apply \(\rho\). The product of the residues is \(a\), so exactly one factor has nonunit residue, and it occurs once. Every other factor has nonzero scalar residue and can be uniquely rescaled to residue one. Every prime inverted by localization divides some such \(b(a)\), by factoring a denominator in \(A\). The distinguished factor of \(b(a)\) is itself \(b(a)\) divided by a scalar and the product of the other factors, with their full multiplicities. This proves generation. For independence, extend \(\rho\) to \(S^{-1}R\to K\). Applied to a relation, it makes the \(K^\times\) coefficient equal to one. Clearing denominators and using unique factorization in \(R\) then makes every exponent zero.

This gives an exact repair test: for \(D\in\mathcal E\), one can divide a chosen coordinate lift \(b(c)\) by \(D^e\), preserving the other lifts in the same coordinate system, **if and only if** \(c\in b^{-1}((D^e))\). In the forward direction this is divisibility. In the reverse direction, write \(b(c)=D^e v\); applying \(\rho\) gives \(\rho v=c\). Assigning \(v\) to \(c\) and retaining the other coordinate lifts defines the new section. The unit-group description identifies candidate factors, not coordinates in their contractions.

**Why the method can stall.** Take instead \(b(s)=x,\ b(t)=y+zy^2+z^2\), still with \(F=z\) and now \(\rho(x,y,z)=(s,t,0)\). Every irreducible \(a\in A\) remains prime in \(R\). Indeed, put \(B=A/(a)\), \(L=\operatorname{Frac}(B)\). The quotient by \(b(a)\) has presentation
\[
B[Y,Z]/(Z^2+Y^2Z+Y-\bar t).
\]
The monic quadratic has no root in \(L(Y)\): a root would belong to the integrally closed ring \(L[Y]\), where it would satisfy \(v(v+Y^2)=-(Y-\bar t)\). Both factors would have degree at most one, whereas their difference has degree two. The quadratic is therefore irreducible over \(L(Y)\). Monicity makes the displayed quotient free on \(1,Z\) over \(B[Y]\), so it embeds in the resulting quadratic field and is a domain. Consequently \(\mathcal E\) is empty.

Nevertheless \(y\notin K(z)\). Here \(z\) is transcendental over \(K\), since \(b(t)\) has positive \(y\)-degree over \(\mathbb C(x,z)\). Writing \(y=N(z)/Q(z)\) would give
\[
zN^2+NQ+(z^2-t)Q^2=0.
\]
For \(N,Q\ne0\) their three term degrees are \(1+2\deg N,\ \deg N+\deg Q,\ 2+2\deg Q\). The middle degree is strictly below the larger outer degree, and the outer degrees have opposite parity. Cancellation is impossible; \(N=0\) also fails. Thus even a nonbirational chart for a known coordinate can require a change other than division by generic units. Here subtracting \(z(y^2+z)\) from \(b(t)\) recovers \(y\) directly.

**Lean record.** The verbatim proof blocks that exited successfully are turns **1, 2, 3, 6, and 7**. They include `mixed_repeated_generic_curve`, `mixed_generic_coprime_residues`, `mixed_generic_reduced_unit_residue`, `mixed_vertical_normal_form`, `mixed_repeated_lift_certificate`, `mixed_all_specializations_no_root`, `mixed_unit_free_chart_not_birational`, `mixed_unique_fiber_factor`, `mixed_split_iff_based_divisor`, `mixed_no_based_factor_iff`, `mixed_power_repair_iff`, and `mixed_old_chart_not_birational`. The direct-sum isomorphism, full contraction formula, and passage from the monic quadratic to primeness above are paper deductions, not separately compiled Lean declarations. Turn 4’s degree rewrite was repaired in turn 7; turn 5’s cusp lemma failed on a `Fin 2` rewrite and is not used.
