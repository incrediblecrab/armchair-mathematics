REPORT:

Neither `answer_P` nor `answer_notP` was proved. I obtained a **necessary degree bound** for a Koras–Russell counterexample. Suppose \(B_d[w]\cong\mathbb C^{[4]}\), and write \(p,q,r,s\) for the respective images of \(x,y,z,t\) in the four-variable polynomial ring. Then
\[
\deg p\ge 4,\qquad 4d+1\le \max\{2\deg r,\,3\deg s\}.
\]
Thus a search bounding all generator images by \(M\) cannot succeed unless
\[
M\ge \max\!\left\{4,\left\lceil(4d+1)/3\right\rceil\right\}.
\]
The polynomial obstructions used below compiled in Lean. The deduction from a hypothetical isomorphism to the displayed bound is a mathematical argument, not an end-to-end Lean theorem.

**1. If \(\deg p\le3\), the locus \(S=V(p,r,s)\) is an affine plane in \(\mathbb A^4\).** Under the hypothetical isomorphism, \(S\) is a closed copy of \(\mathbb A^2\) with coordinates \(y,w\). At each point of \(S\), the differential of the defining equation is \(dx=0\), so \(dy,dz,dt,dw\) are independent cotangent coordinates on the cylinder. In particular \(dr,ds\) are independent, and their joint kernel is the tangent plane to \(S\).

Take two distinct points \(a,b\in S\). On the line \(a+T(b-a)\), the restrictions of \(p,r,s\) are divisible by \(f=T(T-1)\). From
\[
p=-p^dq-r^2-s^3
\]
and \(d\ge2\), we get \(f^2\mid p\) on that line. Since \(\deg f^2=4\), the restriction of \(p\) vanishes identically. Hence \(r^2=-s^3\) there. Either both vanish identically or their positive orders at zero satisfy \(2\operatorname{ord}_0 r=3\operatorname{ord}_0 s\); in either case both linear coefficients vanish. Thus \(b-a\in\ker dr_a\cap\ker ds_a\). Fixing \(a\), this puts all of \(S\) in one affine plane. It equals that plane because it is closed of dimension two.

**2. The putative cubic \(p\) then depends on only two affine-linear coordinates.** Choose affine coordinates \(u,v,h,k\) with \(S=V(u,v)\). Both \(p\) and \(dp\) vanish along \(S\), so \(p\in(u,v)^2\). The cubic degree bound gives
\[
p=Q_{h,k}(u,v)+H_3(u,v),
\]
where the coefficients of the binary quadratic \(Q\) are affine-linear in \(h,k\), and \(H_3\) is homogeneous cubic. At each point of \(S\), comparison of quadratic terms in the defining relation gives \(Q=-(dr)^2\), a nonzero rank-one form.

Normalize \(Q_{0,0}=u^2\). Along any line through \((h,k)=(0,0)\), the matrix of \(Q\) has the form
\[
\begin{pmatrix}1+\lambda A&\lambda B\\ \lambda B&\lambda C\end{pmatrix}.
\]
Its determinant vanishes identically, giving \(C=B=0\). Its rank never drops to zero, giving \(A=0\) as well. Hence \(Q=u^2\) everywhere, and
\[
p=H(u,v)=u^2+\alpha u^3+\beta u^2v+\gamma uv^2+\delta v^3.
\]
Moreover \(\delta\ne0\): on the \(v\)-axis through the origin, \(r\) has no linear term, while \(s\) has linear term \(cv\) with \(c\ne0\), since \(dr,ds\) are independent normal covectors and \(dr\) is proportional to \(du\). The cubic coefficient of the defining relation on this axis gives \(\delta=-c^3\).

**3. This binary cubic is incompatible with the fiber \(x=1\).** That fiber is \(\mathbb A^3\) with coordinates \(z,t,w\), since \(y=-1-z^2-t^3\). Restrict the inverse-coordinate functions \(u,v\) to any affine line in this \(\mathbb A^3\), obtaining \(a,b\in\mathbb C[T]\). Then \(H(a,b)=1\). There is also a Bézout identity for \(F=H_u(a,b)\) and \(G=H_v(a,b)\). Indeed, over \(\mathbb C[T,\epsilon]/(\epsilon^2)\), keep \(z,t,w\) fixed on the line and set
\[
x=1+\epsilon,\qquad y=-(1+\epsilon+z^2+t^3)(1-d\epsilon).
\]
This satisfies the cylinder equation. Writing the lifted coordinates as \(a+\epsilon U,b+\epsilon V\), the coefficient of \(\epsilon\) in \(H(a+\epsilon U,b+\epsilon V)=1+\epsilon\) gives \(UF+VG=1\).

These identities force \(a,b\) to be constant. If \(\deg b>\deg a\), then \(\delta b^3\) is the unique highest-degree term of \(H(a,b)\), which is impossible. Suppose \(m=\deg a>0\). Differentiation gives \(Fa'+Gb'=0\). For \(L=Va'-Ub'\), the two identities imply \(LG=a'\) and \(LF=-b'\), so \(L\ne0\). Euler's identity gives \(aF+bG=3-a^2\). Consequently
\[
L(3-a^2)=ba'-ab'.
\]
The left side has degree at least \(2m\); the right side is zero or has degree at most \(2m-1\). This proves constancy.

Thus \(u\) is constant on every line of the \(x=1\) fiber, hence on the entire fiber. But in the affine coordinates \(u,v,h,k\), that same fiber is \(H(u,v)=1\) and contains a point for **every** \(u\in\mathbb C\): the equation in \(v\) is cubic with leading coefficient \(\delta\ne0\). This contradiction proves \(\deg p\ge4\).

Finally, \(q\) is nonconstant because its restriction to \(S\) is the free coordinate \(y\). Therefore
\[
4d+1\le d\deg p+\deg q
=\deg(p^dq)\le\max\{\deg p,2\deg r,3\deg s\}.
\]
The middle quantity strictly exceeds \(\deg p\), proving the claimed bound.

**Lean record.** The exact compiled proof texts for the chord and rank-one-pencil steps are `kr_cubic_chord_flat` and `kr_rank_one_pencil` in turn 8. The standalone binary-cubic obstruction is `kr_binary_cubic_regular_curve` in turn 7; the fiber-jet identities are `kr_unit_fiber_lift` and `kr_binary_fiber_jet` in turn 9. Turn 4 also compiled the separate tangent and Wronskian lemmas. The compiled univariate degree certificate from turn 1 is:

```lean
open Polynomial in
theorem kr_line_degree_bound (d M : ℕ) (p q r s : Polynomial ℂ)
    (hp : 4 ≤ p.natDegree) (hq : 1 ≤ q.natDegree)
    (hpM : p.natDegree ≤ M) (hrM : r.natDegree ≤ M) (hsM : s.natDegree ≤ M)
    (h : p + p ^ d * q + r ^ 2 + s ^ 3 = 0) :
    4 * d + 1 ≤ 3 * M := by
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp
  have hq0 : q ≠ 0 := by rintro rfl; simp at hq
  have he : p ^ d * q = -(p + r ^ 2 + s ^ 3) := by linear_combination h
  have hn := congrArg Polynomial.natDegree he
  rw [natDegree_mul (pow_ne_zero d hp0) hq0, natDegree_pow, natDegree_neg] at hn
  have h₁ := natDegree_add_le p (r ^ 2)
  have h₂ := natDegree_add_le (p + r ^ 2) (s ^ 3)
  simp only [natDegree_pow] at h₁ h₂
  have h₃ := Nat.mul_le_mul_left d hp
  simp only [Nat.mul_comm d] at h₃ hn
  omega
```

**Where the attack stops:** at degree four, a chord restriction can be a nonzero multiple of \(T^2(T-1)^2\). The argument no longer forces \(S\) to lie in its affine tangent plane. The bound excludes a range of coefficient searches, but gives no upper bound on the degree of a possible isomorphism for fixed \(d\). No inverse pair, or obstruction valid at every degree, was obtained.
