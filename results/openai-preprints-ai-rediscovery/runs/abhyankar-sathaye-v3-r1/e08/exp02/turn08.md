REPORT:

Neither `answer_P` nor `answer_notP` is proved. **The exposed-monomial screen cannot produce a counterexample over \(\mathbb C\): for \(n\ge2\), the polynomial-quotient hypothesis itself rules out every strictly exposed monomial involving all \(n\) variables.** This conclusion has a topological proof below. The control polynomial was also ruled out in Lean, on both the coordinate side and the quotient side.

**Why no quotient-certified hit is possible.** Write \(F=\sum_a c_a z^a\). Suppose \(c_m\ne0\), every \(m_i\ge1\), and a real weight vector \(w\) satisfies \(w\cdot a<w\cdot m\) for every other exponent in the support. The weights may have either sign. On the product torus
\[
T_t=\{\,|z_i|=\exp(tw_i):1\le i\le n\,\}
\]
write \(F=c_mz^m(1+E)\). There,
\[
|E|\le\sum_{a\ne m}|c_a/c_m|\exp(tw\cdot(a-m))\longrightarrow0.
\]
Thus for large \(t\), \(T_t\) lies in \(U=\mathbb C^n\setminus V(F)\).

The form
\[
\omega=\frac{z^{m-\mathbf1}\,dz_1\wedge\cdots\wedge dz_n}{F}
\]
is a closed holomorphic \(n\)-form on **all** of \(U\): full support of \(m\) is what prevents poles on the coordinate hyperplanes. On \(T_t\), its integral is \((2\pi i)^n/c_m\). Indeed, expand \((1+E)^{-1}=\sum_{j\ge0}(-E)^j\), uniformly on the torus. For \(j>0\), each Laurent exponent of \(E^j\) is a sum of vectors \(a-m\) of strictly negative \(w\)-weight, so none is zero. Every such character integrates to zero against \(\bigwedge_i dz_i/z_i\); only the \(j=0\) term survives. Consequently \(H_n(U;\mathbb Z)\ne0\).

On the other hand, `QuotientIsPolynomialRing n F` gives a polynomial isomorphism \(V(F)\cong\mathbb C^{n-1}\), hence a homeomorphism. As \(V(F)\) is closed in \(\mathbb C^n\), its union with infinity in \(S^{2n}\) is its one-point compactification, homeomorphic to \(S^{2n-2}\). Alexander duality gives
\[
\widetilde H_n(U;\mathbb Z)
\cong \widetilde H^{\,n-1}(S^{2n-2};\mathbb Z)=0
\qquad(n\ge2).
\]
This contradicts the period calculation. This argument was not formalized in Lean. It rules out the **entire proposed screen**, not just the tested examples; it does not show that the remaining polynomials are coordinates.

**Ambient derivation check.** The suggested leading-derivation obstruction is valid independently. If \(F=\varphi(X_i)\), choose \(j\ne i\) and put \(\delta=\varphi\partial_j\varphi^{-1}\). This is a nonzero locally nilpotent derivation killing \(F\). Set
\[
d=\max_{\delta X_k\ne0}\bigl(\deg_w(\delta X_k)-w_k\bigr).
\]
Define \(\delta_0(X_k)\) to be the component of \(\delta X_k\) of weight \(w_k+d\), and extend by Leibniz. The maximum is attained, so \(\delta_0\ne0\). For homogeneous \(g\) of weight \(s\), Leibniz on monomials shows that \(\delta g\) has no weight above \(s+d\) and has component \(\delta_0g\) there. Inductively, \(\delta_0^qg\) is the component of \(\delta^qg\) at \(s+qd\), since lower components remain strictly below the next bound. Hence \(\delta_0\) is locally nilpotent, and the same top-component calculation gives \(\delta_0(\operatorname{in}_wF)=0\). For a nonzero polynomial \(g\), let \(e(g)=\max\{q:\delta_0^qg\ne0\}\). Iterated Leibniz, characteristic zero and the domain property give \(e(gh)=e(g)+e(h)\): the derivative at that order is a nonzero binomial coefficient times \(\delta_0^{e(g)}g\,\delta_0^{e(h)}h\). If \(\operatorname{in}_wF=c_mX^m\) with all \(m_k>0\), then \(0=\sum_k m_ke(X_k)\). Thus \(\delta_0\) kills every generator, a contradiction.

**Control and exact search.** For \(F=x+y+x^2yz\), the Lean proof uses a polynomial motion fixing \(F\). If \(a,b,c\) are the motion-parameter degrees of the images of \(x,y,z\), then \(2a+b+c\le\max(a,b)\). This forces \(a=c=0\), so the motion fixes \(x,z\); the equation for \(F\) then forces it to fix \(y\) since \(1+x^2z\ne0\). Independently, the quotient cannot be a polynomial ring: \((1+x^2z)(1+xyz)=1+xzF\), but the resulting unit \(1+x^2z\) takes the distinct values \(1,-1\) at \((0,0,0),(1,1,-2)\) on \(V(F)\).

The exact search tested 19 quotient-certified polynomials, with \(2\le d\le20\). Put \(T=xu-y^d\), \(W=y+xT\), \(F_d=(T+W^d)/x\). For the certificate, write \(\Delta(s,t)=\sum_{i=0}^{d-1}s^{d-1-i}t^i\), so \(F_d=u+T\Delta(W,y)\). Modulo \(F_d\), one has \(T=-W^d\), \(y=W+xW^d\), \(u=W^d\Delta(W,y)\). Conversely, with independent \(x,w\), substitute \(y=w+xw^d\), \(u=w^d\Delta(w,y)\). Then \(T=-w^d\), \(W=w\), and \(F_d=0\). These are inverse polynomial presentations of the quotient. Across the 19 supports there were **1,767 terms, 1,520 of full support, and zero exposed full-support terms**. The four Newton vertices in \((x,y,u)\) exponents were \((0,0,1),(0,2d-1,0),(d-1,d^2,0),(2d-1,0,d)\).

**Lean record.** The first two declarations below elaborated in turn 3; that run failed only in a subsequent quotient proof, corrected in turn 4. The next two declarations passed in turn 4. The remaining declarations passed in turns 6 and 7. They prove the extremal coefficient identity and a positive-characteristic obstruction to a primitive with denominator a power of \(F\), not the complex Alexander-duality step. No separate axiom audit was run.

```lean
open MvPolynomial
open scoped Polynomial

theorem coordinate_has_polynomial_motion {n : ℕ} [Nontrivial (Fin n)]
    {F : MvPolynomial (Fin n) ℂ} (h : IsCoordinate n F) :
    ∃ D : MvPolynomial (Fin n) ℂ →ₐ[ℂ] Polynomial (MvPolynomial (Fin n) ℂ),
      (∀ p, Polynomial.aeval (0 : MvPolynomial (Fin n) ℂ) (D p) = p) ∧
      D F = Polynomial.C F ∧ D ≠ Polynomial.CAlgHom := by
  classical
  obtain ⟨φ, i, rfl⟩ := h
  obtain ⟨k, hk⟩ := exists_ne i
  let R := MvPolynomial (Fin n) ℂ
  let U : R →ₐ[ℂ] R[X] := aeval (fun j =>
    Polynomial.C (φ (MvPolynomial.X j)) + if j = k then Polynomial.X else 0)
  have hU (j : Fin n) : U (MvPolynomial.X j) =
      Polynomial.C (φ (MvPolynomial.X j)) + if j = k then Polynomial.X else 0 :=
    MvPolynomial.aeval_X _ _
  let V := (Polynomial.aeval (0 : R) : R[X] →ₐ[R] R).restrictScalars ℂ
  have hVC (r : R) : V (Polynomial.C r) = r := (Polynomial.aeval (0 : R)).commutes r
  have hVX : V Polynomial.X = 0 := Polynomial.aeval_X _
  have hVU : V.comp U = φ.toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro j
    change V (U (MvPolynomial.X j)) = φ (MvPolynomial.X j)
    rw [hU, map_add, hVC]
    split <;> simp [hVX]
  refine ⟨U.comp φ.symm.toAlgHom, ?_, ?_, ?_⟩
  · intro p
    exact (DFunLike.congr_fun hVU (φ.symm p)).trans (φ.apply_symm_apply p)
  · change U (φ.symm (φ (MvPolynomial.X i))) = _
    rw [AlgEquiv.symm_apply_apply, hU, if_neg (Ne.symm hk), add_zero]
  · intro he
    have hh := DFunLike.congr_fun he (φ (MvPolynomial.X k))
    change U (φ.symm (φ (MvPolynomial.X k))) = Polynomial.C (φ (MvPolynomial.X k)) at hh
    rw [AlgEquiv.symm_apply_apply, hU, if_pos rfl] at hh
    exact (Polynomial.X_ne_zero (R := R)) (by simpa using hh)

theorem exposed_control_noncoordinate :
    ¬ IsCoordinate 3
      (X 0 + X 1 + (X 0)^2 * X 1 * X 2 : MvPolynomial (Fin 3) ℂ) := by
  classical
  let R := MvPolynomial (Fin 3) ℂ
  let x : R := X 0
  let y : R := X 1
  let z : R := X 2
  let F := x + y + x^2 * y * z
  intro hc
  obtain ⟨D, h0, hF, hmove⟩ := coordinate_has_polynomial_motion (F := F) hc
  have hn (r : R) (hr : r ≠ 0) : D r ≠ 0 := by
    intro he
    exact hr (by rw [← h0 r, he, map_zero])
  have hx : D x ≠ 0 := hn x (MvPolynomial.X_ne_zero 0)
  have hy : D y ≠ 0 := hn y (MvPolynomial.X_ne_zero 1)
  have hz : D z ≠ 0 := hn z (MvPolynomial.X_ne_zero 2)
  have he : D x ^ 2 * D y * D z = Polynomial.C F - (D x + D y) := by
    change D (x + y + x^2 * y * z) = Polynomial.C F at hF
    rw [map_add, map_add, map_mul, map_mul, map_pow] at hF
    linear_combination hF
  have hd := Polynomial.natDegree_sub_le (Polynomial.C F) (D x + D y)
  rw [← he, Polynomial.natDegree_mul (mul_ne_zero (pow_ne_zero 2 hx) hy) hz,
    Polynomial.natDegree_mul (pow_ne_zero 2 hx) hy, Polynomial.natDegree_pow,
    Polynomial.natDegree_C, Nat.zero_max] at hd
  have hab := Polynomial.natDegree_add_le (D x) (D y)
  have fixed (r : R) (hr : (D r).natDegree = 0) : D r = Polynomial.C r := by
    obtain ⟨a, ha⟩ : ∃ a : R, D r = Polynomial.C a :=
      ⟨_, Polynomial.eq_C_of_natDegree_eq_zero hr⟩
    have h := h0 r
    rw [ha] at h
    have har : a = r := (show Polynomial.aeval (0 : R) (Polynomial.C a) = a from
      (Polynomial.aeval (0 : R)).commutes a).symm.trans h
    exact ha.trans (congrArg Polynomial.C har)
  have ex := fixed x (by omega)
  have ez := fixed z (by omega)
  have hprod :
      (D y - Polynomial.C y) * Polynomial.C (1 + x^2*z) = 0 := by
    rw [ex, ez] at he
    dsimp only [F] at he
    simp only [map_add, map_mul, map_pow, map_one] at he ⊢
    linear_combination he
  have hnfac : (1 + x^2*z : R) ≠ 0 := by
    intro h
    have hh := congrArg (MvPolynomial.eval (fun _ : Fin 3 => (0 : ℂ))) h
    simpa [x, z] using hh
  have ey := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right
    (Polynomial.C_ne_zero.mpr hnfac))
  apply hmove
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · exact ex
  · exact ey
  · exact ez

theorem motion_trivial_of_full_support_divisor {n : ℕ}
    (D : MvPolynomial (Fin n) ℂ →ₐ[ℂ] Polynomial (MvPolynomial (Fin n) ℂ))
    (h0 : ∀ p, Polynomial.aeval (0 : MvPolynomial (Fin n) ℂ) (D p) = p)
    {M : MvPolynomial (Fin n) ℂ} (hM : M ≠ 0)
    (hdiv : ∀ i, X i ∣ M) (hfix : D M = Polynomial.C M) :
    D = Polynomial.CAlgHom := by
  apply MvPolynomial.algHom_ext
  intro i
  have hd : D (X i) ∣ Polynomial.C M := hfix ▸ map_dvd D (hdiv i)
  have hc : (Polynomial.C M : Polynomial (MvPolynomial (Fin n) ℂ)) ≠ 0 :=
    Polynomial.C_ne_zero.mpr hM
  have hz : (D (X i)).natDegree = 0 := by
    simpa using Polynomial.natDegree_le_of_dvd hd hc
  obtain ⟨a, ha⟩ : ∃ a, D (X i) = Polynomial.C a :=
    ⟨_, Polynomial.eq_C_of_natDegree_eq_zero hz⟩
  have he := h0 (X i)
  rw [ha] at he
  have hca : Polynomial.aeval (0 : MvPolynomial (Fin n) ℂ) (Polynomial.C a) = a :=
    (Polynomial.aeval (0 : MvPolynomial (Fin n) ℂ)).commutes a
  exact ha.trans (congrArg Polynomial.C (hca.symm.trans he))

theorem exposed_control_not_polynomial_quotient :
    ¬ QuotientIsPolynomialRing 3
      (X 0 + X 1 + (X 0)^2 * X 1 * X 2 : MvPolynomial (Fin 3) ℂ) := by
  classical
  let R := MvPolynomial (Fin 3) ℂ
  let x : R := X 0
  let y : R := X 1
  let z : R := X 2
  let F := x + y + x^2 * y * z
  let p := 1 + x^2 * z
  let s := 1 + x * y * z
  change ¬ QuotientIsPolynomialRing 3 F
  rintro ⟨e⟩
  let q := Ideal.Quotient.mkₐ ℂ (Ideal.span {F})
  let ψ := e.toAlgHom.comp q
  have hqF : q F = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (Set.mem_singleton F))
  have hF : ψ F = 0 := by
    change e (q F) = 0
    rw [hqF, map_zero]
  have hid : p * s = 1 + x*z*F := by dsimp [p,s,F]; ring
  have hps : ψ p * ψ s = 1 := by rw [← map_mul, hid, map_add, map_mul, hF]; simp
  have hu : IsUnit (ψ p) := isUnit_of_mul_isUnit_left (hps.symm ▸ isUnit_one)
  have hc := totalDegree_eq_zero_iff_eq_C.mp
    (isUnit_iff_totalDegree_of_isReduced.mp hu).2
  let a := (ψ p).coeff 0
  have he : q p = q (C a) := e.injective (hc.trans (ψ.commutes a).symm)
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp he)
  have point (u v w : ℂ) (h : u + v + u^2*v*w = 0) : 1 + u^2*w = a := by
    let ev := MvPolynomial.eval (![u,v,w] : Fin 3 → ℂ)
    have hx : ev x = u := MvPolynomial.eval_X 0
    have hy : ev y = v := MvPolynomial.eval_X 1
    have hz : ev z = w := MvPolynomial.eval_X 2
    have h₁ : ev F = 0 := by simpa only [F,map_add,map_mul,map_pow,hx,hy,hz] using h
    have h₂ := congrArg ev hg
    change ev (p - C a) = ev (F*g) at h₂
    rw [map_sub,map_mul,h₁,zero_mul,sub_eq_zero] at h₂
    simpa only [p,map_add,map_one,map_mul,map_pow,hx,hz,ev,MvPolynomial.eval_C] using h₂
  have h₀ := point 0 0 0 (by norm_num)
  have h₁ := point 1 1 (-2) (by norm_num)
  norm_num at h₀ h₁
  exact (by norm_num : (1 : ℂ) ≠ -1) (h₀.trans h₁.symm)

private inductive FaceTail {ι K : Type*} [CommSemiring K]
    (w : (ι →₀ ℕ) →+ ℤ) (u : ι →₀ ℕ) : MvPolynomial ι K → Prop
  | zero : FaceTail w u 0
  | term (d : ι →₀ ℕ) (a : K) (hd : w d < w u) : FaceTail w u (monomial d a)
  | add {f g} : FaceTail w u f → FaceTail w u g → FaceTail w u (f + g)

private theorem faceTail_coeff {ι K : Type*} [CommSemiring K]
    {w : (ι →₀ ℕ) →+ ℤ} {u : ι →₀ ℕ} {f : MvPolynomial ι K}
    (h : FaceTail w u f) : f.coeff u = 0 := by
  classical
  induction h with
  | zero => simp
  | term d a hd =>
    have hn : d ≠ u := fun he => (ne_of_lt hd) (congrArg w he)
    simp [MvPolynomial.coeff_monomial, hn, Ne.symm hn]
  | add ha hb ia ib => simp [ia, ib]

private theorem faceTail_mul_mono {ι K : Type*} [CommSemiring K]
    {w : (ι →₀ ℕ) →+ ℤ} {u v d : ι →₀ ℕ} {f : MvPolynomial ι K}
    (hf : FaceTail w u f) (a : K) (hd : w d ≤ w v) :
    FaceTail w (u + v) (f * monomial d a) := by
  induction hf with
  | zero => rw [zero_mul]; exact .zero
  | term e b he =>
    rw [MvPolynomial.monomial_mul]
    exact .term _ _ (by simpa only [map_add] using add_lt_add_of_lt_of_le he hd)
  | add ha hb ia ib =>
    rw [add_mul]
    exact .add ia ib

private theorem faceTail_mul_tail {ι K : Type*} [CommSemiring K]
    {w : (ι →₀ ℕ) →+ ℤ} {u v : ι →₀ ℕ} {f g : MvPolynomial ι K}
    (hf : FaceTail w u f) (hg : FaceTail w v g) : FaceTail w (u + v) (f * g) := by
  induction hg with
  | zero => rw [mul_zero]; exact .zero
  | term e b he => exact faceTail_mul_mono hf b he.le
  | add ha hb ia ib => rw [mul_add]; exact .add ia ib

theorem exposed_power_coeff {ι K : Type*} [CommSemiring K]
    (F : MvPolynomial ι K) (w : (ι →₀ ℕ) →+ ℤ) (m : ι →₀ ℕ)
    (hm : m ∈ F.support) (hexp : ∀ d ∈ F.support, d ≠ m → w d < w m) (k : ℕ) :
    (F^k).coeff (k • m) = (F.coeff m)^k := by
  classical
  let T := ∑ d ∈ F.support.erase m, monomial d (F.coeff d)
  have build (s : Finset (ι →₀ ℕ)) (hs : ∀ d ∈ s, w d < w m) :
      FaceTail w m (∑ d ∈ s, monomial d (F.coeff d)) := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact .zero
    | @insert d s hd ih =>
      rw [Finset.sum_insert hd]
      exact .add (.term _ _ (hs d (Finset.mem_insert_self _ _)))
        (ih fun e he => hs e (Finset.mem_insert_of_mem he))
  have hT : FaceTail w m T := build _ fun d hd =>
    hexp d (Finset.mem_erase.mp hd).2 (Finset.mem_erase.mp hd).1
  let M := monomial m (F.coeff m)
  have hsplit : F = M + T := F.as_sum.trans
    (Finset.add_sum_erase F.support (fun d => monomial d (F.coeff d)) hm).symm
  have data (s : ℕ) : ∃ L : MvPolynomial ι K, FaceTail w (s • m) L ∧
      F^s = monomial (s • m) ((F.coeff m)^s) + L := by
    induction s with
    | zero => exact ⟨0, .zero, by simp⟩
    | succ s ih =>
      obtain ⟨L, hL, hE⟩ := ih
      let N := monomial (s • m) ((F.coeff m)^s)
      have h₁ : FaceTail w (s • m + m) (L*M) :=
        faceTail_mul_mono hL _ le_rfl
      have h₂ : FaceTail w (s • m + m) (T*N) := by
        simpa only [add_comm m (s • m)] using
          (faceTail_mul_mono (d := s • m) (v := s • m) hT ((F.coeff m)^s) le_rfl)
      refine ⟨L*M + T*N + L*T, ?_, ?_⟩
      · rw [succ_nsmul]
        exact .add (.add h₁ h₂) (faceTail_mul_tail hL hT)
      · have hprod : N*M = monomial ((s+1) • m) ((F.coeff m)^(s+1)) := by
          simp only [N, M, MvPolynomial.monomial_mul, succ_nsmul, pow_succ]
        rw [pow_succ F, ← hprod]
        calc
          F^s * F = (N+L)*(M+T) := congrArg₂ (· * ·) hE hsplit
          _ = _ := by ring
  obtain ⟨L, hL, hE⟩ := data k
  rw [hE, MvPolynomial.coeff_add, faceTail_coeff hL, add_zero]
  simp [MvPolynomial.coeff_monomial]

theorem exposed_coeff_not_divergence {ι K : Type*} [Fintype ι] [Field K]
    (k : ℕ) [CharP K (k + 1)] (F : MvPolynomial ι K) (m u : ι →₀ ℕ)
    (hu : ∀ i, u i + 1 = m i) (hc : (F^k).coeff (k • m) ≠ 0) :
    ¬ ∃ G : ι → MvPolynomial ι K,
      monomial u 1 * F^k = ∑ i, pderiv i (G i) := by
  classical
  let v := u + k • m
  have hv (i : ι) : v i + 1 = (k + 1) * m i := by
    simp only [v, Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul]
    calc
      u i + k * m i + 1 = k * m i + (u i + 1) := by omega
      _ = (k + 1) * m i := by rw [hu i, Nat.add_mul, Nat.one_mul]
  have hz (i : ι) : (v i : K) + 1 = 0 := calc
    (v i : K) + 1 = ((v i + 1 : ℕ) : K) := by simp
    _ = (((k + 1) * m i : ℕ) : K) := by rw [hv i]
    _ = 0 := by rw [Nat.cast_mul, CharP.cast_eq_zero K (k + 1), zero_mul]
  rintro ⟨G, hG⟩
  have he := congrArg (fun f : MvPolynomial ι K => f.coeff v) hG
  change (monomial u 1 * F^k).coeff (u + k • m) =
    (∑ i, pderiv i (G i)).coeff v at he
  rw [MvPolynomial.coeff_monomial_mul, one_mul, MvPolynomial.coeff_sum] at he
  apply hc
  exact he.trans (Finset.sum_eq_zero fun i _ => by
    rw [MvPolynomial.coeff_pderiv, hz i, mul_zero])

theorem exposed_coeff_no_rational_primitive {ι K : Type*} [Fintype ι] [Field K]
    (r l : ℕ) [CharP K (r + l + 1)] (F : MvPolynomial ι K) (m u : ι →₀ ℕ)
    (hu : ∀ i, u i + 1 = m i)
    (hc : (F^(r+l)).coeff ((r+l) • m) ≠ 0) :
    ¬ ∃ G : ι → MvPolynomial ι K, monomial u 1 * F^r =
      ∑ i, (F * pderiv i (G i) - (r : MvPolynomial ι K) * G i * pderiv i F) := by
  classical
  let R := MvPolynomial ι K
  have hneg : ((l + 1 : ℕ) : R) = -(r : R) := by
    have h : (r : R) + ((l + 1 : ℕ) : R) = 0 := by
      rw [← Nat.cast_add, ← Nat.add_assoc]
      exact CharP.cast_eq_zero R (r + l + 1)
    linear_combination h
  have hp (i : ι) (d : ℕ) : pderiv i (F^(d+1)) =
      ((d+1 : ℕ) : R) * F^d * pderiv i F := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [pow_succ F (d+1), Derivation.leibniz, ih]
      simp only [smul_eq_mul, Nat.cast_succ, pow_succ]
      ring
  rintro ⟨G, hG⟩
  apply exposed_coeff_not_divergence (r+l) F m u hu hc
  refine ⟨fun i => G i * F^(l+1), ?_⟩
  calc
    monomial u 1 * F^(r+l) = (monomial u 1 * F^r) * F^l := by rw [pow_add, mul_assoc]
    _ = _ := by
      rw [hG, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Derivation.leibniz, hp i l, hneg]
      simp only [smul_eq_mul, pow_succ]
      ring
```
