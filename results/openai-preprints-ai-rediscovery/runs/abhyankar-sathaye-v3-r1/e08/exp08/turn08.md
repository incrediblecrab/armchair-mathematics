REPORT:

Neither `answer_P` nor `answer_notP` was proved. The graded divisibility lemma and a stronger derivation-based version compiled in Lean. There is also a **conditional affirmative result**, proved below on paper: if some lifts of polynomial quotient coordinates satisfy the proposed positive-weight bound, then \(F\) is a coordinate. Under that bound, a polynomial coordinate system of eigenvectors need not be assumed separately. What remains unproved is the existence of such lifts and weights for arbitrary \(F\).

**Lean results.** The exact proof text for `normalJac_shift_no_single`, `NormalJacHomogeneous`, `normalJac_residue_injective`, `normalJac_power_shift`, and `normalJac_nonnegative_piece` is the complete Turn 2 block; it compiled with exit 0. For `normalJac_darboux_residue`, `normalJac_same_cofactor`, and `normalJac_eigen_multiple`, the exact proof text is the complete Turn 4 block, also exit 0. The two main conclusions, with their compiled Lean proofs using those helpers, are:

```lean
theorem normalJac_nonnegative_piece {R : Type*} [CommRing R] [IsDomain R]
    (p : R →+ (ℤ →₀ R)) (H : R) (hH : H ≠ 0)
    (hstep : ∀ (v : R) (i : ℤ), p (H * v) i = H * p v (i - 1))
    (hlift : ∀ r : R, ∃ s : R, NormalJacHomogeneous p 0 s ∧
      Ideal.Quotient.mk (Ideal.span {H - 1}) s = Ideal.Quotient.mk (Ideal.span {H - 1}) r)
    (m : ℕ) (r : R) :
    NormalJacHomogeneous p (m : ℤ) r ↔
      ∃ s : R, NormalJacHomogeneous p 0 s ∧ r = H ^ m * s := by
  let Q := Ideal.Quotient.mk (Ideal.span {H - 1})
  have hQ : Q H = 1 := by
    have hz : Q (H - 1) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    rwa [map_sub, map_one, sub_eq_zero] at hz
  have shift (s : R) (hs : NormalJacHomogeneous p 0 s) :
      NormalJacHomogeneous p (m : ℤ) (H ^ m * s) := by
    simpa only [zero_add] using normalJac_power_shift p H hstep hs m
  constructor
  · intro hr
    obtain ⟨s, hs, he⟩ := hlift r
    have hprod : Q (H ^ m * s) = Q s := by rw [map_mul, map_pow, hQ, one_pow, one_mul]
    exact ⟨s, hs, normalJac_residue_injective p H hH hstep hr (shift s hs)
      (he.symm.trans hprod.symm)⟩
  · rintro ⟨s, hs, rfl⟩
    exact shift s hs

open MvPolynomial

theorem normalJac_eigen_multiple {ι : Type*}
    (D : MvPolynomial ι ℂ →+ MvPolynomial ι ℂ)
    (hD : ∀ x y, D (x * y) = x * D y + y * D x)
    {F H g : MvPolynomial ι ℂ} (hpos : 0 < F.totalDegree)
    (hunit : IsUnit (Ideal.Quotient.mk (Ideal.span {F}) (D F)))
    (hH : D H = g * H) (hres : Ideal.Quotient.mk (Ideal.span {F}) H = 1)
    (hlift : ∀ r : MvPolynomial ι ℂ, ∃ s : MvPolynomial ι ℂ, D s = 0 ∧
      Ideal.Quotient.mk (Ideal.span {F}) s = Ideal.Quotient.mk (Ideal.span {F}) r)
    {r : MvPolynomial ι ℂ} (hr : D r = g * r) :
    ∃ s : MvPolynomial ι ℂ, D s = 0 ∧ r = H * s := by
  obtain ⟨s, hs, he⟩ := hlift r
  refine ⟨s, hs, normalJac_same_cofactor D hD hpos hunit hr ?_ ?_⟩
  · rw [hD, hs, hH, mul_zero, zero_add]
    ring
  · rw [map_mul, hres, one_mul]
    exact he.symm
```

The first result gives \(R_m=H^mR_0\) for \(m\ge0\). Indeed, if a nonzero \(q\) has extreme degrees \(a\le b\), then \((H-1)q\) has nonzero components in degrees \(a\) and \(b+1\), so cannot be homogeneous. Thus reduction modulo \(H-1\) is injective on each homogeneous piece. If degree-zero residues generate the quotient, the image of the subalgebra \(R_0\) is the whole quotient. For \(r\in R_m\), lift its residue to \(s\in R_0\); \(H^m s\) has the same degree and residue as \(r\), so they are equal.

The second result does not require a grading. Its key fact is that if \(Dr=gr\), \(F\mid r\), and \(DF\) is a unit modulo \(F\), then \(r=0\). In fact, writing \(r=F^k u\) for \(k\ge1\), applying \(D\), and cancelling \(F^{k-1}\) gives
\[
k(DF)u+F(Du)=gFu.
\]
Modulo \(F\), the coefficient \(k\,DF\) is a unit, so \(F\mid u\). Induction gives divisibility by arbitrarily high powers of the positive-degree polynomial \(F\), impossible for nonzero \(r\). Applying this to a difference gives uniqueness for a fixed cofactor \(g\).

**Weighted-lift criterion (paper proof, not a compiled theorem).** Put \(R=\mathbb C[x_1,\ldots,x_n]\), \(B=R/(F)\), and let \(b_1,\ldots,b_{n-1}\) lift a polynomial coordinate system of \(B\). Suppose there are positive integer weights \(w_j\) with
\[
\sum_i\deg_w b_i\ \le\ \sum_j w_j .
\]
Then \(F\) is a coordinate.

1. Define \(D(p)=\det J(b_1,\ldots,b_{n-1},p)\). This is a derivation and \(Db_i=0\). Every nonzero determinant term differentiates once in each variable, so its weighted degree is at most \(\deg_w p+\sum_i\deg_w b_i-\sum_jw_j\). Hence \(D\) preserves every space \(L_m\) of polynomials of weighted degree at most \(m\). These spaces are finite-dimensional because all weights are positive.

2. In \(B^n\), the vectors \(db_1,\ldots,db_{n-1},dF\) generate: modulo \(B\,dF\) this is precisely the assertion that the differentials of the quotient coordinates generate \(\Omega_{B/\mathbb C}\). The square matrix of these vectors therefore has unit determinant in \(B\). Its determinant is \(\overline{DF}\), and the units of \(B\) are the nonzero scalars. Write \(DF=c+FK\), \(c\in\mathbb C^\times\). If \(K\ne0\), then
   \[
   \deg_w F+\deg_w K=\deg_w(DF-c)\le\deg_w F.
   \]
   Thus \(K\) is scalar. In both cases \(DF=c+\lambda F\) for some \(\lambda\in\mathbb C\).

3. On the union of the \(L_m\), write \(D=S+N\) by setting \(S=\alpha\,\mathrm{id}\) on the generalized \(\alpha\)-eigenspace of \(D\), and \(N=D-S\). This is consistent on nested pieces since membership in a generalized eigenspace is the equation \((D-\alpha)^k u=0\) for some \(k\). Both parts preserve each \(L_m\), and \(N\) is locally nilpotent. They are derivations: if \(u,v\) have generalized eigenvalues \(\alpha,\beta\), the iterated Leibniz formula for \((D-\alpha-\beta)^k(uv)\) gives zero for sufficiently large \(k\). Thus \(uv\) has generalized eigenvalue \(\alpha+\beta\) when nonzero, which gives Leibniz for \(S\), hence for \(N\).

4. A derivation of \(R\) killing all the \(b_i\) and \(F\) is zero. Indeed, \(b_1,\ldots,b_{n-1},F\) are algebraically independent: from a nonzero polynomial relation cancel the largest common power of its last indeterminate, using \(F\ne0\), and reduce modulo \(F\). This gives a nonzero relation among the quotient coordinates. Consequently \(\operatorname{Frac}R\) is algebraic over \(\mathbb C(b_1,\ldots,b_{n-1},F)\). The extension is separable, so a derivation vanishing on that subfield vanishes on the whole fraction field, by differentiating minimal polynomials.

5. If \(\lambda=0\), then \(D^2F=0\), so \(S\) kills \(F\) and all the \(b_i\). Step 4 gives \(S=0\). Thus \(D\) is locally nilpotent with slice \(t=F/c\). Explicitly, if \(D^m r\ne0\) and \(D^{m+1}r=0\), subtracting \((D^m r)t^m/m!\) lowers the highest nonvanishing derivative. This proves \(R=(\ker D)[t]\); applying \(D^m\) to a purported degree-\(m\) relation proves polynomial independence. Modulo \(t\), one obtains \(\ker D\simeq B\). Choosing polynomial coordinates of \(\ker D\) and adjoining \(F\) completes \(F\) to a coordinate system.

6. If \(\lambda\ne0\), let \(H=1+(\lambda/c)F\). Then \(DH=\lambda H\). The nilpotent part \(N\) kills the eigenvectors \(H,b_1,\ldots,b_{n-1}\), hence kills \(F\). Step 4 now gives \(N=0\): **\(D\) itself is semisimple on every \(L_m\)**. It has polynomial eigen-coordinates for the following reason. For each variable weight \(m\), let
   \[
   U_m=L_m\cap\mathbb C[x_j:w_j<m].
   \]
   This is \(D\)-stable since \(D x_j\in L_{w_j}\). The quotient \(L_m/U_m\) has basis the classes of the weight-\(m\) variables: no other monomial involving such a variable has weight at most \(m\). Take an eigenbasis of a \(D\)-stable complement of \(U_m\) in \(L_m\). Its elements are an invertible linear change of the weight-\(m\) variables plus polynomials in lower-weight variables. Doing this in increasing weight gives polynomial coordinates \(y_1,\ldots,y_n\); the substitution is inverted one weight at a time. This argument does not require an integral normalization of the eigenvalues.

7. Every \(\lambda\)-eigenvector \(u\) is divisible by \(H\). Choose \(s\in\mathbb C[b_1,\ldots,b_{n-1}]\) with \(\bar s=\bar u\). Then \(Ds=0\), and \(u-Hs\) is a \(\lambda\)-eigenvector divisible by \(F\). The compiled same-cofactor result gives \(u=Hs\). Now expand \(H\) in the eigen-coordinates \(y_j\). By Leibniz, every monomial is an eigenvector; by linear independence, every monomial occurring in \(H\) has eigenvalue \(\lambda\). Thus \(H\) divides each of those monomials. By `allFibers_irreducible`, \(H=(\lambda/c)(F+c/\lambda)\) is irreducible, hence prime in \(R\). From one nonzero monomial it follows that \(H\) divides some \(y_j\). That coordinate is irreducible, so \(H\) is a nonzero scalar multiple of \(y_j\). Therefore \(F=(c/\lambda)(H-1)\) is a coordinate.

**Example and limits.** For \(F=z\), \(b=(x(1+z),y)\), ordinary weights give equality \(2+1=3\). Writing \(H=1+z\), one gets \(Dx=-x,\ Dy=0,\ DH=H\). The monomial \(x^iy^jH^k\) has eigenvalue \(k-i\); hence \(R_0=\mathbb C[xH,y]\) and \(R_d=H^d\mathbb C[xH,y]\) for every \(d\ge0\). This recovers the requested divisibility although \(D^m x=(-1)^m x\) never vanishes.

In Turn 7, `normalJac_prime_hits_eigenaxis` and the affine-coordinate helpers elaborated. The combined `normalJac_coordinate_of_eigenchart` did **not** compile: `rw [a, ...]` tried to use the local scalar `a` as a rewrite rule. Unfolding it with `change (l * c⁻¹) * c = l` is an untested repair. The filtration and eigen-coordinate construction above was not formalized.

The weight bound is a genuine restriction on the chosen lifts: even for \(F=z\), the valid lifts \((x+zx^2,y)\) fail it for **every** positive weighting, since their degree sum is \(2w_x+w_z+w_y>w_x+w_y+w_z\). Other lifts work for this \(F\), so that failure is not a counterexample. The line gives a sufficient criterion, not a decision of \(P\).
