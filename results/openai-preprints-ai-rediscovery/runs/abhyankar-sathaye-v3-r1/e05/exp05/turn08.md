REPORT:

Neither `answer_P` nor `answer_notP` is proved. The fixed-axis approach does give a **graph classification** for the proposed family: if \(r\ge2\), \(M=\prod_{i=1}^r y_i^{a_i}\) with every \(a_i>0\), and \(\mathbb C[x,y_1,\ldots,y_r]/(f(x,M))\) is a polynomial ring in \(r\) variables, then
\[
f(x,w)=\lambda\bigl(x-p(w)\bigr)
\quad\text{for some }\lambda\in\mathbb C^\times,\ p\in\mathbb C[w].
\]
The exponents need not be relatively prime. The proof below is mathematical; the graph extraction and coordinate construction were also checked in Lean. The characteristic-zero specialization and smoothness steps were not formalized.

**1. Counting gives exactly one axis root.** Write \(F=f(x,M)\) and \(h(x)=f(x,0)\). The quotient hypothesis makes \(F\) a nonzero nonunit and \((F)\) prime, so \(F\) is irreducible. In particular \(h\ne0\): otherwise \(M\mid F\), whereas \(M\) has at least two nonunit factors.

Let \(s\) be the number of distinct complex roots of \(h\). To preserve both \(s\) and the quotient hypothesis in a finite field, choose polynomial tuples \(A(t),B(Z)\) representing the two directions of the quotient isomorphism. With \(Z=(x,y_1,\ldots,y_r)\), they satisfy
\[
F(A)=0,\qquad B(A)=t,\qquad A_i(B)-Z_i=F H_i
\]
for polynomials \(H_i\). Take the finitely generated \(\mathbb Z\)-subalgebra of \(\mathbb C\) containing all coefficients in these identities, the coefficients of \(f\), all roots of \(h\), the inverse of its leading coefficient, and inverses of all differences of distinct roots. A maximal residue field is finite: the maximal ideal contracts to a maximal ideal of the Jacobson ring \(\mathbb Z\), and Zariski’s lemma applies over that finite prime field. In the residue field and every finite extension, the factorization of \(h\) still has exactly \(s\) distinct roots. The identities for \(A,B\) give inverse bijections between the hypersurface points and affine \(r\)-space, so the hypersurface count is \(q^r\).

Over \(\mathbb F_q\), the zero fiber of \(M\) has \(q^r-(q-1)^r\) points. On \((\mathbb F_q^\times)^r\), the monomial map is a group homomorphism. By cyclicity its image has order \((q-1)/e\), where \(e=\gcd(q-1,a_1,\ldots,a_r)\). Thus every nonempty nonzero fiber has \(e(q-1)^{r-1}\) points, exactly \((q-1)^{r-1}\) in the primitive case. Since \(r\ge2\), all nonzero fibers contribute zero modulo \(q-1\). Consequently
\[
1\equiv q^r
 \equiv s\bigl(q^r-(q-1)^r\bigr)
 \equiv s\pmod{q-1}.
\]
Take an extension with \(q-1>\max(1,\deg h)\). Then \(s=1\).

The same fixed-axis conclusion works for a polynomial invariant under a diagonal torus fixing \(x\) and having nonzero transverse weights \(b_i\). Choose a prime \(\ell>\max(1,\deg h,|b_1|,\ldots,|b_r|)\), invert \(\ell\) before reduction, and extend the finite residue field to contain a primitive \(\ell\)-th root \(\zeta\). The action \(y_i\mapsto\zeta^{b_i}y_i\) fixes precisely the axis; every other orbit has size \(\ell\). Hence \(s\equiv q^r\equiv1\bmod\ell\), again giving \(s=1\) if \(h\ne0\). In this torus setting \(h=0\) identically is impossible by smoothness: invariance kills all transverse first derivatives along the axis, and then the axial derivative would vanish there too.

**2. The root is simple.** Let \(c\) be the unique root. For the monomial family, every transverse first derivative of \(M\) vanishes at \(y=0\), since \(r\ge2\) and all exponents are positive. Thus the gradient of \(F\) at \((c,0)\) is \((h'(c),0,\ldots,0)\). The hypersurface is isomorphic to affine \(r\)-space and hence smooth, so \(h'(c)\ne0\). Over \(\mathbb C\) this gives \(h(x)=a(x-c)\) with \(a\ne0\).

**3. Total-degree descent gives the graph without classifying an affine curve.** Write \(f(x,w)=a(x-c)+wH(x,w)\). In the polynomial quotient, denote the images of \(x,M\) by \(X,W\). Then
\[
X=c+WG,\qquad G=-H(X,W)/a\in S:=\mathbb C[X,W].
\]
I claim \(X\in\mathbb C[W]\). If \(W\) is constant, evaluation at the common zero \((c,0)\) forces \(W=0\), and the claim follows. Otherwise use total degree in the polynomial ring supplied by the quotient isomorphism. Every \(z\in S\) has the form \(d+Wb\) for \(d\in\mathbb C\), \(b\in S\): this holds for the generators \(X,W\) and is closed under addition and multiplication. If \(b\ne0\), then
\[
\deg W+\deg b=\deg(z-d)\le\deg z .
\]
Since \(\deg W>0\), strong induction gives \(b\in\mathbb C[W]\), hence \(z\in\mathbb C[W]\). Applying this to \(X\) yields \(F\mid x-p(M)\) in the original ring.

The graph \(x-p(M)\) is irreducible: the substitution \(x\mapsto x-p(M)\) fixing all \(y_i\) is an automorphism. Its nonunit divisor \(F\) therefore differs from it by a nonzero scalar. Substitution \(w\mapsto M\) is injective on \(\mathbb C[x,w]\), since distinct powers of the nonconstant monomial \(M\) have distinct exponent vectors. This proves the claimed identity for \(f\) itself. Conversely every such graph has polynomial quotient, by evaluation at \(x=p(M)\).

**Lean results.** The two counting declarations below were accepted in turn 3; that submission exited nonzero only on subsequent unrelated `#check` commands. The degree-descent and graph-divisibility declarations compiled in turn 5, and the final three coordinate declarations compiled in turn 7. Their proof text follows.

```lean
theorem axis_count_modEq {k : Type*} [Field k] [Fintype k]
    {p r : ℕ} [Fact p.Prime] (u : Fin r → k)
    (hu : ∀ i, u i ^ p = 1) (hne : ∀ i, u i ≠ 1)
    (f : k → (Fin r → k) → k)
    (hinv : ∀ x y, f x (fun i => u i * y i) = f x y) :
    Nat.card {z : k × (Fin r → k) // f z.1 z.2 = 0} ≡
      Nat.card {x : k // f x 0 = 0} [MOD p] := by
  classical
  let S := {z : k × (Fin r → k) // f z.1 z.2 = 0}
  let T : S → S := fun z =>
    ⟨(z.1.1, fun i => u i * z.1.2 i), (hinv _ _).trans z.2⟩
  have iter (m : ℕ) (z : S) :
      (T^[m] z).1 = (z.1.1, fun i => u i ^ m * z.1.2 i) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      change ((T^[m] z).1.1, fun i => u i * (T^[m] z).1.2 i) = _
      rw [ih]
      simp only [pow_succ', mul_assoc]
  have hper : T^[p ^ 1] = id := by
    funext z
    apply Subtype.ext
    simpa [hu] using iter p z
  have hzero (z : Function.fixedPoints T) : z.1.1.2 = 0 := by
    funext i
    have h := congrArg (fun t : S => t.1.2 i) z.2
    change u i * z.1.1.2 i = z.1.1.2 i at h
    have hz : (u i - 1) * z.1.1.2 i = 0 := by rw [sub_mul, one_mul, h, sub_self]
    exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (hne i))
  let e : Function.fixedPoints T ≃ {x : k // f x 0 = 0} :=
    { toFun := fun z => ⟨z.1.1.1, hzero z ▸ z.1.2⟩
      invFun := fun x => ⟨⟨(x.1, 0), x.2⟩, by
        apply Subtype.ext
        exact Prod.ext rfl (funext fun i => mul_zero (u i))⟩
      left_inv := fun z => by
        apply Subtype.ext
        apply Subtype.ext
        exact Prod.ext rfl (hzero z).symm
      right_inv := fun x => rfl }
  have hc := Equiv.Perm.card_fixedPoints_modEq (p := p) (n := 1) hper
  change Nat.card S ≡ _ [MOD p]
  rw [← Nat.card_congr e]
  simpa only [Nat.card_eq_fintype_card] using hc

theorem axis_count_one {k : Type*} [Field k] [Fintype k]
    {p r : ℕ} [hp : Fact p.Prime] (u : Fin r → k)
    (hu : ∀ i, u i ^ p = 1) (hne : ∀ i, u i ≠ 1)
    (f : k → (Fin r → k) → k)
    (hinv : ∀ x y, f x (fun i => u i * y i) = f x y)
    (hq : Fintype.card k ≡ 1 [MOD p])
    (hcount : Nat.card {z : k × (Fin r → k) // f z.1 z.2 = 0} = Fintype.card k ^ r)
    (hsmall : Nat.card {x : k // f x 0 = 0} < p) :
    Nat.card {x : k // f x 0 = 0} = 1 := by
  have h := axis_count_modEq u hu hne f hinv
  rw [hcount] at h
  have hq' := hq.pow r
  rw [one_pow] at hq'
  exact (h.symm.trans hq').eq_of_lt_of_lt hsmall hp.out.one_lt
```

```lean
open MvPolynomial

theorem axis_adjoin_of_linear_residue {σ : Type*}
    (x w g : MvPolynomial σ ℂ) (c : ℂ) (hw : 0 < w.totalDegree)
    (hg : g ∈ Algebra.adjoin ℂ ({x, w} : Set _)) (hx : x = C c + w * g) :
    x ∈ Algebra.adjoin ℂ ({w} : Set _) := by
  let S := Algebra.adjoin ℂ ({x, w} : Set (MvPolynomial σ ℂ))
  let W := Algebra.adjoin ℂ ({w} : Set (MvPolynomial σ ℂ))
  have hcS (a : ℂ) : C a ∈ S := S.algebraMap_mem a
  have hcW (a : ℂ) : C a ∈ W := W.algebraMap_mem a
  have hwW : w ∈ W := Algebra.subset_adjoin (Set.mem_singleton w)
  have expand (z : MvPolynomial σ ℂ) (hz : z ∈ S) :
      ∃ d : ℂ, ∃ b ∈ S, z = C d + w * b := by
    change z ∈ Algebra.adjoin ℂ ({x, w} : Set _) at hz
    induction hz using Algebra.adjoin_induction with
    | mem a ha =>
      rcases Set.mem_insert_iff.mp ha with h | h
      · subst a
        exact ⟨c, g, hg, hx⟩
      · have he : a = w := Set.mem_singleton_iff.mp h
        exact ⟨0, 1, S.one_mem, by simp [he]⟩
    | algebraMap a =>
      exact ⟨a, 0, S.zero_mem, by simp [MvPolynomial.algebraMap_eq]⟩
    | add a b ha hb ia ib =>
      obtain ⟨s, u, hu, ea⟩ := ia
      obtain ⟨t, v, hv, eb⟩ := ib
      exact ⟨s + t, u + v, S.add_mem hu hv, by rw [ea, eb, map_add]; ring⟩
    | mul a b ha hb ia ib =>
      obtain ⟨s, u, hu, ea⟩ := ia
      obtain ⟨t, v, hv, eb⟩ := ib
      refine ⟨s * t, u * b + C s * v, S.add_mem (S.mul_mem hu hb) (S.mul_mem (hcS s) hv), ?_⟩
      rw [ea, eb, map_mul]
      ring
  have hw0 : w ≠ 0 := by
    intro h
    simp [h] at hw
  have finish (d : ℕ) : ∀ z ∈ S, z.totalDegree = d → z ∈ W := by
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro z hz hdz
      obtain ⟨s, u, hu, e⟩ := expand z hz
      by_cases h0 : u = 0
      · rw [e, h0, mul_zero, add_zero]
        exact hcW s
      have he : z - C s = w * u := by rw [e]; ring
      have hle := totalDegree_sub z (C s)
      rw [he, totalDegree_mul_of_isDomain hw0 h0, totalDegree_C, Nat.max_zero] at hle
      have huW := ih u.totalDegree (by omega) u hu rfl
      rw [e]
      exact W.add_mem (hcW s) (W.mul_mem hwW huW)
  exact finish _ x (Algebra.subset_adjoin (by simp)) rfl

theorem axis_graph_dvd {n : ℕ} (F x w g : MvPolynomial (Fin n) ℂ) (c : ℂ)
    (hF : QuotientIsPolynomialRing n F)
    (hg : g ∈ Algebra.adjoin ℂ ({x, w} : Set _))
    (hx : F ∣ x - (C c + w * g))
    (hpoint : ∃ z : Fin n → ℂ, eval z F = 0 ∧ eval z w = 0) :
    ∃ p : Polynomial ℂ, F ∣ x - Polynomial.aeval w p := by
  obtain ⟨e⟩ := hF
  let ψ := e.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ (Ideal.span {F}))
  have ker (a b : MvPolynomial (Fin n) ℂ) : ψ a = ψ b ↔ F ∣ a - b := by
    change e (Ideal.Quotient.mk _ a) = e (Ideal.Quotient.mk _ b) ↔ _
    rw [e.injective.eq_iff, Ideal.Quotient.eq, Ideal.mem_span_singleton]
  have hC (a : ℂ) : ψ (C a) = C a := ψ.commutes a
  have hres := (ker _ _).mpr hx
  rw [map_add, map_mul, hC] at hres
  let S := Algebra.adjoin ℂ ({ψ x, ψ w} : Set _)
  have incl : Algebra.adjoin ℂ ({x, w} : Set _) ≤ S.comap ψ := by
    apply Algebra.adjoin_le
    intro z hz
    change ψ z ∈ S
    rcases Set.mem_insert_iff.mp hz with h | h
    · subst z
      exact Algebra.subset_adjoin (by simp)
    · obtain rfl := Set.mem_singleton_iff.mp h
      exact Algebra.subset_adjoin (by simp)
  have hxW : ψ x ∈ Algebra.adjoin ℂ ({ψ w} : Set _) := by
    by_cases hw : 0 < (ψ w).totalDegree
    · exact axis_adjoin_of_linear_residue _ _ _ c hw (incl hg) hres
    · let a := constantCoeff (ψ w)
      have he : ψ w = C a :=
        totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_not_pos hw)
      obtain ⟨Q, hQ⟩ := (ker w (C a)).mp (he.trans (hC a).symm)
      obtain ⟨z, hz, hwz⟩ := hpoint
      have hh := congrArg (eval z) hQ
      simp only [map_sub, map_mul, eval_C, hwz, hz, zero_mul, zero_sub, neg_eq_zero] at hh
      rw [hres, he, hh, map_zero, zero_mul, add_zero]
      exact Subalgebra.algebraMap_mem _ c
  let W := Algebra.adjoin ℂ ({w} : Set _)
  have le : Algebra.adjoin ℂ ({ψ w} : Set _) ≤ W.map ψ := by
    apply Algebra.adjoin_le
    intro z hz
    obtain rfl := Set.mem_singleton_iff.mp hz
    exact ⟨w, Algebra.subset_adjoin (Set.mem_singleton w), rfl⟩
  obtain ⟨b, hb, eb⟩ := le hxW
  change b ∈ Algebra.adjoin ℂ ({w} : Set _) at hb
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hb
  obtain ⟨p, rfl⟩ := hb
  exact ⟨p, (ker _ _).mp eb.symm⟩
```

```lean
open MvPolynomial

theorem axis_affine_equiv {n : ℕ} (a : ℂ) (ha : a ≠ 0)
    (v : MvPolynomial (Fin n) ℂ) :
    ∃ φ : MvPolynomial (Fin (n+1)) ℂ ≃ₐ[ℂ] MvPolynomial (Fin (n+1)) ℂ,
      φ (X 0) = C a * (X 0 - rename Fin.succ v) := by
  let R := MvPolynomial (Fin (n+1)) ℂ
  let V : R := rename Fin.succ v
  let sub (z : R) : R →ₐ[ℂ] R := aeval (Fin.cases z (fun j => X j.succ))
  have sX (z : R) (i : Fin (n+1)) :
      sub z (X i) = (Fin.cases z (fun j => X j.succ) : Fin (n+1) → R) i := by
    dsimp only [sub, R]
    first | apply MvPolynomial.aeval_X | simp [MvPolynomial.aeval_def]
  have s0 (z : R) : sub z (X 0) = z := by simpa using sX z 0
  have ss (z : R) (j : Fin n) : sub z (X j.succ) = X j.succ := by
    simpa using sX z j.succ
  have sc (z : R) (b : ℂ) : sub z (C b) = C b := (sub z).commutes b
  have fixed (z : R) : sub z V = V := by
    have he : (sub z).comp (rename (R := ℂ) (Fin.succ : Fin n → Fin (n+1))) =
        rename Fin.succ := by
      ext1 i
      change sub z (rename Fin.succ (X i)) = rename Fin.succ (X i)
      simpa only [rename_X] using ss z i
    exact DFunLike.congr_fun he v
  let f := sub (C a * (X 0 - V))
  let g := sub (C a⁻¹ * X 0 + V)
  have hl : (C a⁻¹ : R) * C a = 1 := by rw [← map_mul, inv_mul_cancel₀ ha, map_one]
  have hr : (C a : R) * C a⁻¹ = 1 := by rw [mul_comm, hl]
  have fg : f.comp g = AlgHom.id ℂ R := by
    ext1 i
    refine Fin.cases ?_ (fun j => ?_) i
    · change f (g (X 0)) = X 0
      simp only [f, g, s0, map_add, map_mul, sc, fixed, ← mul_assoc, hl, one_mul,
        sub_add_cancel]
    · change f (g (X j.succ)) = X j.succ
      simp only [f, g, ss]
  have gf : g.comp f = AlgHom.id ℂ R := by
    ext1 i
    refine Fin.cases ?_ (fun j => ?_) i
    · change g (f (X 0)) = X 0
      simp only [f, g, s0, map_sub, map_mul, sc, fixed, add_sub_cancel_right,
        ← mul_assoc, hr, one_mul]
    · change g (f (X j.succ)) = X j.succ
      simp only [f, g, ss]
  exact ⟨AlgEquiv.ofAlgHom f g fg gf, s0 _⟩

theorem axis_coordinate_of_dvd_graph {n : ℕ} (F : MvPolynomial (Fin (n+1)) ℂ)
    (v : MvPolynomial (Fin n) ℂ) (hnon : ¬ IsUnit F)
    (hdvd : F ∣ X 0 - rename Fin.succ v) :
    IsCoordinate (n+1) F := by
  obtain ⟨e, he⟩ := axis_affine_equiv (1 : ℂ) one_ne_zero v
  have hX : Irreducible (X (0 : Fin (n+1)) : MvPolynomial (Fin (n+1)) ℂ) :=
    prime_X.irreducible
  have hirr : Irreducible ((X 0 : MvPolynomial (Fin (n+1)) ℂ) - rename Fin.succ v) := by
    simpa only [he, map_one, one_mul] using (MulEquiv.irreducible_iff e).mpr hX
  obtain ⟨b, hb⟩ := hdvd
  have hub := (hirr.isUnit_or_isUnit hb).resolve_left hnon
  obtain ⟨hu, hdeg⟩ := isUnit_iff_totalDegree_of_isReduced.mp hub
  let d : ℂ := b.coeff 0
  have hb' : b = C d := totalDegree_eq_zero_iff_eq_C.mp hdeg
  have hd : d ≠ 0 := isUnit_iff_ne_zero.mp hu
  obtain ⟨φ, hφ⟩ := axis_affine_equiv d⁻¹ (inv_ne_zero hd) v
  refine ⟨φ, 0, ?_⟩
  rw [hφ, hb, hb']
  calc
    C d⁻¹ * (F * C d) = (C d⁻¹ * C d) * F := by ring
    _ = F := by rw [← map_mul, inv_mul_cancel₀ hd, map_one, one_mul]

theorem axis_coordinate_of_graph_relation {n : ℕ} (F : MvPolynomial (Fin (n+1)) ℂ)
    (w : MvPolynomial (Fin n) ℂ)
    (hpoint : ∃ z : Fin (n+1) → ℂ, eval z F = 0)
    (hp : ∃ p : Polynomial ℂ, F ∣ X 0 - Polynomial.aeval (rename Fin.succ w) p) :
    IsCoordinate (n+1) F := by
  obtain ⟨p, hp⟩ := hp
  obtain ⟨z, hz⟩ := hpoint
  have hn : ¬ IsUnit F := by
    intro hu
    have h := hu.map (eval z)
    rw [hz] at h
    exact not_isUnit_zero h
  apply axis_coordinate_of_dvd_graph F (Polynomial.aeval w p) hn
  rwa [← Polynomial.aeval_algHom_apply (rename (R := ℂ) (Fin.succ : Fin n → Fin (n+1))) w p]
```

**Limit of the line:** for this family the linear axis restriction yields \(X-c=WG\) with \(G\) in the **two-generator** algebra \(\mathbb C[X,W]\). That membership is what lets degree descent repeat. A general polynomial with linear axis restriction yields only \(X-c=\sum_i y_iG_i\); the argument gives neither a single transverse \(W\) nor the required membership. The fixed-axis count therefore supplies an obstruction beyond the monomial family, but not a completion for arbitrary \(F\).
