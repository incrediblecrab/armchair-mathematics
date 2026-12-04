```lean
open MvPolynomial
open scoped Polynomial

private theorem parallel_graph_section_irreducible {m : ℕ}
    (F : MvPolynomial (Fin (m + 2)) ℂ) (v : MvPolynomial (Fin (m + 1)) ℂ)
    (hF : QuotientIsPolynomialRing (m + 2) F)
    (hv : QuotientIsPolynomialRing (m + 1)
      (aeval (Fin.cases v (fun j => X j)) F)) (a : ℂ) :
    Irreducible (aeval (Fin.cases (v + C a) (fun j => X j)) F) := by
  let A := MvPolynomial (Fin (m + 2)) ℂ
  let B := MvPolynomial (Fin (m + 1)) ℂ
  let s (w : B) : A →ₐ[ℂ] B := aeval (Fin.cases w (fun j => X j))
  let b : B →ₐ[ℂ] A := rename Fin.succ
  let G (w : B) : A := X 0 - b w
  have sx (w : B) (i : Fin (m + 2)) :
      s w (X i) = Fin.cases w (fun j => (X j : B)) i := aeval_X _ _
  have s0 (w : B) : s w (X 0) = w := by simpa using sx w 0
  have ss (w : B) (j : Fin (m + 1)) : s w (X j.succ) = X j := by
    simpa using sx w j.succ
  have bx (j : Fin (m + 1)) : b (X j) = X j.succ := by
    change rename Fin.succ (X j) = X j.succ
    rw [MvPolynomial.rename_X]
  have sb (w z : B) : s w (b z) = z := by
    have h : (s w).comp b = AlgHom.id ℂ B := by
      apply MvPolynomial.algHom_ext
      intro j
      change s w (b (X j)) = X j
      rw [bx, ss]
    exact DFunLike.congr_fun h z
  have ks (w : B) : RingHom.ker (s w) = Ideal.span {G w} := by
    let I := Ideal.span {G w}
    let p := Ideal.Quotient.mkₐ ℂ I
    have h : (p.comp b).comp (s w) = p := by
      apply MvPolynomial.algHom_ext
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · change p (b (s w (X 0))) = p (X 0)
        rw [s0]
        exact (Ideal.Quotient.eq.mpr
          (show X 0 - b w ∈ I from Ideal.subset_span (Set.mem_singleton _))).symm
      · change p (b (s w (X j.succ))) = p (X j.succ)
        rw [ss, bx]
    apply le_antisymm
    · intro z hz
      change s w z = 0 at hz
      have he : p (b (s w z)) = p z := DFunLike.congr_fun h z
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change p z = 0
      rw [← he, hz, map_zero, map_zero]
    · apply Ideal.span_le.mpr
      intro z hz
      obtain rfl := Set.mem_singleton_iff.mp hz
      change s w (X 0 - b w) = 0
      rw [map_sub, s0, sb, sub_self]
  have hir : Irreducible F := by
    simpa using Problem.allFibers_irreducible (by omega) hF 0
  obtain ⟨e⟩ := hF
  let q : A →ₐ[ℂ] B := e.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ (Ideal.span {F}))
  have hq : Function.Surjective q :=
    e.surjective.comp (Ideal.Quotient.mkₐ_surjective ℂ _)
  have kq : RingHom.ker q = Ideal.span {F} := by
    ext z
    change e (Ideal.Quotient.mk _ z) = 0 ↔ _
    rw [← map_zero e, e.injective.eq_iff, Ideal.Quotient.eq_zero_iff_mem]
  have qF : q F = 0 := show F ∈ RingHom.ker q from
    kq ▸ Ideal.subset_span (Set.mem_singleton F)
  have square (w : B) : Nonempty
      ((B ⧸ Ideal.span {s w F}) ≃ₐ[ℂ] (B ⧸ Ideal.span {q (G w)})) := by
    let J := Ideal.span {q (G w)}
    let t := Ideal.Quotient.mkₐ ℂ J
    apply Problem.fixedSquare_quotient F q (s w) b t hq
      (Ideal.Quotient.mkₐ_surjective ℂ J) (sb w) kq
    rw [ks, Ideal.map_span, Set.image_singleton]
    ext z
    exact Ideal.Quotient.eq_zero_iff_mem.symm
  obtain ⟨ev⟩ := square v
  obtain ⟨e0⟩ := hv
  have hG : QuotientIsPolynomialRing (m + 1) (q (G v)) := ⟨ev.symm.trans e0⟩
  have hi := Problem.allFibers_irreducible (by omega) hG a
  have he : q (G (v + C a)) = q (G v) - C a := by
    have bc : b (C a) = C a := b.commutes a
    have qc : q (C a) = C a := q.commutes a
    simp only [G, map_sub, map_add, bc, qc]
    ring
  rw [← he] at hi
  letI : IsDomain (B ⧸ Ideal.span {q (G (v + C a))}) :=
    (Ideal.Quotient.isDomain_iff_prime _).mpr ((Ideal.span_singleton_prime hi.ne_zero).mpr hi.prime)
  obtain ⟨ea⟩ := square (v + C a)
  have hp := (Ideal.Quotient.isDomain_iff_prime (Ideal.span {s (v + C a) F})).mp
    (Function.Injective.isDomain ea ea.injective)
  have hn : s (v + C a) F ≠ 0 := by
    intro hz
    have hm : F ∈ Ideal.span {G (v + C a)} := by rw [← ks]; exact hz
    obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp hm
    have hu := (hir.isUnit_or_isUnit hg).resolve_left (fun h => hi.not_isUnit (h.map q))
    rw [hg, map_mul] at qF
    exact hi.ne_zero ((mul_eq_zero.mp qF).resolve_right (hu.map q).ne_zero)
  exact ((Ideal.span_singleton_prime hn).mp hp).irreducible

private theorem affine_y_graph_quotient (t : ℂ) (ht : t ≠ 0) (h : ℂ[X]) :
    QuotientIsPolynomialRing 2 (C t * X 1 + Polynomial.aeval (X 0) h) := by
  let B := MvPolynomial (Fin 2) ℂ
  let L := MvPolynomial (Fin 1) ℂ
  let f : B := C t * X 1 + Polynomial.aeval (X 0) h
  let u : L := -(C t⁻¹ * Polynomial.aeval (X 0) h)
  let s : B →ₐ[ℂ] L := aeval ![X 0, u]
  let b : L →ₐ[ℂ] B := aeval (fun _ => X 0)
  have sx : s (X 0) = X 0 := aeval_X _ _
  have sy : s (X 1) = u := aeval_X _ _
  have bx (i : Fin 1) : b (X i) = X 0 := aeval_X _ _
  have hl : (C t⁻¹ : B) * C t = 1 := by rw [← map_mul, inv_mul_cancel₀ ht, map_one]
  have hr : (C t : L) * C t⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ ht, map_one]
  have hsf : s f = 0 := by
    change s (C t * X 1 + Polynomial.aeval (X 0) h) = 0
    rw [map_add, map_mul, show s (C t) = C t from s.commutes t, sy,
      ← Polynomial.aeval_algHom_apply s (X 0) h, sx]
    change C t * (-(C t⁻¹ * _)) + _ = 0
    rw [mul_neg, ← mul_assoc, hr, one_mul, neg_add_cancel]
  have hb : b u = -(C t⁻¹ * Polynomial.aeval (X 0) h) := by
    change b (-(C t⁻¹ * Polynomial.aeval (X 0) h)) = _
    rw [map_neg, map_mul, show b (C t⁻¹) = C t⁻¹ from b.commutes _,
      ← Polynomial.aeval_algHom_apply b (X 0) h, bx]
  let I := Ideal.span {f}
  let q := Ideal.Quotient.mkₐ ℂ I
  have hq : q f = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (Set.mem_singleton _))
  have hy : q (b u) = q (X 1) := by
    have e : C t⁻¹ * f = X 1 - b u := by
      rw [hb]
      change C t⁻¹ * (C t * X 1 + _) = _
      rw [mul_add, ← mul_assoc, hl, one_mul, sub_neg_eq_add]
    have hz : q (C t⁻¹ * f) = 0 := by rw [map_mul, hq, mul_zero]
    rw [e, map_sub, sub_eq_zero] at hz
    exact hz.symm
  have kills (g : B) (hg : g ∈ I) : s g = 0 := by
    obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp hg
    rw [hv, map_mul, hsf, zero_mul]
  let l := Ideal.Quotient.liftₐ I s kills
  have hlq (g : B) : l (q g) = s g :=
    DFunLike.congr_fun (Ideal.Quotient.liftₐ_comp I s kills) g
  have back : (q.comp b).comp s = q := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · change q (b (s (X 0))) = q (X 0)
      rw [sx, bx]
    · change q (b (s (X 1))) = q (X 1)
      rwa [sy]
  change Nonempty ((B ⧸ I) ≃ₐ[ℂ] L)
  refine ⟨AlgEquiv.ofAlgHom l (q.comp b) ?_ ?_⟩
  · apply MvPolynomial.algHom_ext
    intro i
    change l (q (b (X i))) = X i
    rw [hlq, bx, sx]
    exact congrArg (fun j : Fin 1 => (X j : L)) (Subsingleton.elim (α := Fin 1) 0 i)
  · apply AlgHom.ext
    intro z
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ I z
    change q (b (l (q g))) = q g
    rw [hlq]
    exact DFunLike.congr_fun back g

theorem isCoordinate_of_univariate_leading_coefficient
    (k : ℂ[X]) (hk : k ≠ 0) (p : (ℂ[X])[X])
    (hF : QuotientIsPolynomialRing 3
      (Problem.planeCoeffHom k * X 2 + p.eval₂ Problem.planeCoeffHom (X 1))) :
    IsCoordinate 3 (Problem.planeCoeffHom k * X 2 + p.eval₂ Problem.planeCoeffHom (X 1)) := by
  classical
  let A := MvPolynomial (Fin 3) ℂ
  let B := MvPolynomial (Fin 2) ℂ
  let F : A := Problem.planeCoeffHom k * X 2 + p.eval₂ Problem.planeCoeffHom (X 1)
  let S (a : ℂ) : A →ₐ[ℂ] B := aeval (Fin.cases (C a) (fun j => X j))
  let V (a : ℂ) := p.map (Polynomial.evalRingHom a)
  have s0 (a : ℂ) : S a (X 0) = C a := aeval_X _ _
  have s1 (a : ℂ) : S a (X 1) = X 0 := aeval_X _ _
  have s2 (a : ℂ) : S a (X 2) = X 1 := aeval_X _ _
  have sc (a d : ℂ) : S a (C d) = C d := (S a).commutes d
  have cc (d : ℂ) : Problem.planeCoeffHom (Polynomial.C d) = C d :=
    (Polynomial.aeval (X 0 : A)).commutes d
  have cx : Problem.planeCoeffHom Polynomial.X = X 0 := Polynomial.aeval_X _
  have coef (a : ℂ) (g : ℂ[X]) : S a (Problem.planeCoeffHom g) = C (g.eval a) := by
    induction g using Polynomial.induction_on' with
    | add g h hg hh => simp only [map_add, Polynomial.eval_add, hg, hh]
    | monomial n d =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      simp only [map_mul, map_pow, cx, cc, s0, sc, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
  have spec (a : ℂ) : S a F = C (k.eval a) * X 1 + Polynomial.aeval (X 0) (V a) := by
    have tail (h : (ℂ[X])[X]) : S a (h.eval₂ Problem.planeCoeffHom (X 1)) =
        Polynomial.aeval (X 0 : B) (h.map (Polynomial.evalRingHom a)) := by
      induction h using Polynomial.induction_on' with
      | add g h hg hh => simp only [Polynomial.eval₂_add, Polynomial.map_add, map_add, hg, hh]
      | monomial n d =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial]
        simp only [Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X,
          Polynomial.eval₂_C, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
          Polynomial.map_X, map_mul, map_pow, coef, s1, Polynomial.aeval_C,
          Polynomial.aeval_X]
        <;> rfl
    change S a (Problem.planeCoeffHom k * X 2 + _) = _
    rw [map_add, map_mul, coef, s2, tail]
  obtain ⟨c, hc⟩ : ∃ c : ℂ, k.eval c ≠ 0 := by
    by_contra! h
    exact hk (Polynomial.funext (fun z => by simpa using h z))
  have hgood : QuotientIsPolynomialRing 2 (S c F) := by
    rw [spec]
    exact affine_y_graph_quotient _ hc _
  have hall (a : ℂ) : Irreducible (S a F) := by
    have H := parallel_graph_section_irreducible (m := 1) F (C c) hF hgood (a - c)
    have he : (C c : B) + C (a - c) = C a := by
      rw [← map_add]
      exact congrArg C (by ring)
    rw [he] at H
    exact H
  have linear (a : ℂ) (ha : k.IsRoot a) :
      ∃ b d : ℂ, b ≠ 0 ∧ V a = Polynomial.C b * Polynomial.X + Polynomial.C d := by
    have hi := hall a
    rw [spec, show k.eval a = 0 from ha, map_zero, zero_mul, zero_add] at hi
    let w : ℂ[X] →ₐ[ℂ] B := Polynomial.aeval (X 0)
    let r : B →ₐ[ℂ] ℂ[X] := aeval (fun _ => Polynomial.X)
    have left (g : ℂ[X]) : r (w g) = g := by
      have H : r.comp w = AlgHom.id ℂ ℂ[X] := by
        apply Polynomial.algHom_ext
        change r (w Polynomial.X) = Polynomial.X
        rw [show w Polynomial.X = X 0 from Polynomial.aeval_X _]
        exact MvPolynomial.aeval_X _ _
      exact DFunLike.congr_fun H g
    change Irreducible (w (V a)) at hi
    have hir : Irreducible (V a) := by
      refine irreducible_iff.mpr ⟨fun h => hi.not_isUnit (h.map w), ?_⟩
      intro f g h
      have he : w (V a) = w f * w g := by rw [h, map_mul]
      rcases hi.isUnit_or_isUnit he with hf | hg
      · exact Or.inl (by simpa only [left] using hf.map r)
      · exact Or.inr (by simpa only [left] using hg.map r)
    obtain ⟨z, hz⟩ : ∃ z : ℂ, (V a).IsRoot z := by
      by_contra hn
      have hroots : (V a).roots = 0 := by
        by_contra h
        obtain ⟨z, hz⟩ := Multiset.exists_mem_of_ne_zero h
        exact hn ⟨z, (Polynomial.mem_roots hir.ne_zero).mp hz⟩
      have he := (IsAlgClosed.splits (V a)).eq_prod_roots
      rw [hroots] at he
      have he' : V a = Polynomial.C (V a).leadingCoeff := by simpa using he
      apply hir.not_isUnit
      rw [he']
      exact (isUnit_iff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hir.ne_zero)).map
        Polynomial.C
    obtain ⟨g, hg⟩ := Polynomial.dvd_iff_isRoot.mpr hz
    have hu := (hir.isUnit_or_isUnit hg).resolve_left (Polynomial.not_isUnit_X_sub_C z)
    obtain ⟨b, hb, hbg⟩ := Polynomial.isUnit_iff.mp hu
    refine ⟨b, -(z * b), isUnit_iff_ne_zero.mp hb, ?_⟩
    rw [hg, ← hbg, map_neg, map_mul]
    ring
  obtain ⟨d, hl, hr⟩ := Problem.inverse_mod_of_linear_fibers k hk p linear
  exact Problem.coordinate_of_inverse_mod k hk p d hl hr
```
