```lean
open MvPolynomial
open scoped Polynomial

set_option maxHeartbeats 800000 in
theorem irreducible_parallel_slices_of_polynomial_slice {m : ℕ}
    (F : MvPolynomial (Fin (m + 2)) ℂ)
    (hF : QuotientIsPolynomialRing (m + 2) F) (c₀ : ℂ)
    (h₀ : QuotientIsPolynomialRing (m + 1)
      (aeval (Fin.cases (C c₀) (fun j : Fin (m + 1) => X j)) F))
    (c : ℂ) :
    Irreducible (aeval (Fin.cases (C c) (fun j : Fin (m + 1) => X j)) F :
      MvPolynomial (Fin (m + 1)) ℂ) := by
  let A := MvPolynomial (Fin (m + 2)) ℂ
  let B := MvPolynomial (Fin (m + 1)) ℂ
  let r (a : ℂ) : A →ₐ[ℂ] B := aeval (Fin.cases (C a) (fun j => X j))
  let b : B →ₐ[ℂ] A := rename Fin.succ
  change Irreducible (r c F)
  have hrX (a : ℂ) (i : Fin (m + 2)) :
      r a (X i) = (Fin.cases (C a) (fun j => X j) : Fin (m + 2) → B) i :=
    MvPolynomial.aeval_X _ _
  have hr0 (a : ℂ) : r a (X 0) = C a := by simpa using hrX a 0
  have hrs (a : ℂ) (i : Fin (m + 1)) : r a (X i.succ) = X i := by
    simpa using hrX a i.succ
  have hb (i : Fin (m + 1)) : b (X i) = X i.succ := by
    change rename Fin.succ (X i) = X i.succ
    rw [MvPolynomial.rename_X]
  have hsec (a : ℂ) (s : B) : r a (b s) = s := by
    have H : (r a).comp b = AlgHom.id ℂ B := by
      apply MvPolynomial.algHom_ext
      intro i
      change r a (b (X i)) = X i
      rw [hb, hrs]
    exact DFunLike.congr_fun H s
  let I (a : ℂ) : Ideal A := Ideal.span {X 0 - C a}
  have hker (a : ℂ) : RingHom.ker (r a) = I a := by
    let π := Ideal.Quotient.mkₐ ℂ (I a)
    have hπ : π (X 0) = π (C a) :=
      Ideal.Quotient.eq.mpr (Ideal.subset_span (Set.mem_singleton _))
    have H : (π.comp b).comp (r a) = π := by
      apply MvPolynomial.algHom_ext
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · change π (b (r a (X 0))) = π (X 0)
        rw [hr0, (show b (C a) = C a from b.commutes a)]
        exact hπ.symm
      · change π (b (r a (X j.succ))) = π (X j.succ)
        rw [hrs, hb]
    apply le_antisymm
    · intro s hs
      change r a s = 0 at hs
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change π s = 0
      have he : π (b (r a s)) = π s := DFunLike.congr_fun H s
      rw [← he, hs, map_zero, map_zero]
    · apply Ideal.span_le.mpr
      intro s hs
      obtain rfl := Set.mem_singleton_iff.mp hs
      change r a (X 0 - C a) = 0
      rw [map_sub, hr0, (show r a (C a) = C a from (r a).commutes a), sub_self]
  obtain ⟨e⟩ := hF
  let q : A →ₐ[ℂ] B := e.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ (Ideal.span {F}))
  have hq : Function.Surjective q :=
    e.surjective.comp (Ideal.Quotient.mkₐ_surjective ℂ _)
  have hkq : RingHom.ker q = Ideal.span {F} := by
    ext s
    change e (Ideal.Quotient.mk (Ideal.span {F}) s) = 0 ↔ s ∈ Ideal.span {F}
    rw [← map_zero e, e.injective.eq_iff, Ideal.Quotient.eq_zero_iff_mem]
  let u : B := q (X 0)
  let J (a : ℂ) : Ideal B := Ideal.span {u - C a}
  have square (a : ℂ) :
      Nonempty ((B ⧸ Ideal.span {r a F}) ≃ₐ[ℂ] (B ⧸ J a)) := by
    let t := Ideal.Quotient.mkₐ ℂ (J a)
    apply Problem.fixedSquare_quotient F q (r a) b t hq
      (Ideal.Quotient.mkₐ_surjective ℂ _) (hsec a) hkq
    have ht : RingHom.ker t = J a := by
      ext s
      exact Ideal.Quotient.eq_zero_iff_mem
    rw [ht, hker]
    change Ideal.map q (Ideal.span {X 0 - C a}) = Ideal.span {u - C a}
    rw [Ideal.map_span, Set.image_singleton]
    rw [map_sub, (show q (C a) = C a from q.commutes a)]
  obtain ⟨s₀⟩ := square c₀
  obtain ⟨v₀⟩ := h₀
  have hu₀ : QuotientIsPolynomialRing (m + 1) (u - C c₀) :=
    ⟨s₀.symm.trans v₀⟩
  have hir : Irreducible (u - C c) := by
    have H := Problem.allFibers_irreducible (by omega : 1 ≤ m + 1) hu₀ (c - c₀)
    have he : u - C c₀ - C (c - c₀) = u - C c := by rw [map_sub]; abel
    rwa [he] at H
  have hJ : (J c).IsPrime := (Ideal.span_singleton_prime hir.ne_zero).mpr hir.prime
  letI : IsDomain (B ⧸ J c) := (Ideal.Quotient.isDomain_iff_prime _).mpr hJ
  obtain ⟨sc⟩ := square c
  have hp : (Ideal.span {r c F}).IsPrime :=
    (Ideal.Quotient.isDomain_iff_prime _).mp (Function.Injective.isDomain sc sc.injective)
  suffices hn : r c F ≠ 0 from ((Ideal.span_singleton_prime hn).mp hp).irreducible
  intro hz
  have hvan (s : A) (hs : s ∈ Ideal.span {F}) : r c s = 0 := by
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hs
    rw [hw, map_mul, hz, zero_mul]
  let l := Ideal.Quotient.liftₐ (Ideal.span {F}) (r c) hvan
  let f : B →ₐ[ℂ] B := l.comp e.symm.toAlgHom
  have hf (s : A) : f (q s) = r c s := by
    change l (e.symm (e ((Ideal.Quotient.mkₐ ℂ (Ideal.span {F})) s))) = r c s
    exact (congrArg l (e.symm_apply_apply _)).trans
      (DFunLike.congr_fun (Ideal.Quotient.liftₐ_comp _ (r c) hvan) s)
  have hsur : Function.Surjective f :=
    fun s => ⟨q (b s), (hf _).trans (hsec c s)⟩
  apply hir.ne_zero
  apply sub_eq_zero.mpr
  apply Problem.pencil_hopfian f.toRingHom hsur
  exact (hf (X 0)).trans ((hr0 c).trans (f.commutes c).symm)

private theorem plane_graph_slice (a : ℂ) (ha : a ≠ 0) (s : ℂ[X]) :
    QuotientIsPolynomialRing 2
      (C a * X 1 + Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) s) := by
  let B := MvPolynomial (Fin 2) ℂ
  let L := MvPolynomial (Fin 1) ℂ
  let y : L := X 0
  let v : L := Polynomial.aeval y s
  let f : B →ₐ[ℂ] L := aeval ![y, -(C a⁻¹ * v)]
  let b : L →ₐ[ℂ] B := aeval (fun _ => X 0)
  have fy : f (X 0) = y := MvPolynomial.aeval_X _ _
  have fz : f (X 1) = -(C a⁻¹ * v) := MvPolynomial.aeval_X _ _
  have hby : b y = X 0 := MvPolynomial.aeval_X _ _
  have hv : b v = Polynomial.aeval (X 0 : B) s := by
    change b (Polynomial.aeval y s) = _
    rw [← Polynomial.aeval_algHom_apply b, hby]
  let G : B := C a * X 1 + Polynomial.aeval (X 0 : B) s
  let I := Ideal.span {G}
  let π := Ideal.Quotient.mkₐ ℂ I
  have hf : f G = 0 := by
    change f (C a * X 1 + Polynomial.aeval (X 0 : B) s) = 0
    rw [map_add, map_mul, (show f (C a) = C a from f.commutes a), fz,
      ← Polynomial.aeval_algHom_apply f, fy]
    change C a * -(C a⁻¹ * v) + v = 0
    rw [mul_neg, ← mul_assoc, ← map_mul, mul_inv_cancel₀ ha, map_one, one_mul, neg_add_cancel]
  have hI (g : B) (hg : g ∈ I) : f g = 0 := by
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hg
    rw [hw, map_mul, hf, zero_mul]
  let l := Ideal.Quotient.liftₐ I f hI
  have hl (g : B) : l (π g) = f g :=
    DFunLike.congr_fun (Ideal.Quotient.liftₐ_comp I f hI) g
  let inv := π.comp b
  refine ⟨AlgEquiv.ofAlgHom l inv ?_ ?_⟩
  · apply MvPolynomial.algHom_ext
    intro i
    have hi : i = 0 := by
      apply Fin.ext
      have hlt := i.isLt
      change i.val < 1 at hlt
      change i.val = 0
      omega
    subst i
    change l (π (b y)) = y
    rw [hl, hby, fy]
  · have H : inv.comp f = π := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · change π (b (f (X 0))) = π (X 0)
        rw [fy, hby]
      · change π (b (f (X 1))) = π (X 1)
        rw [fz, map_neg b, map_mul b, (show b (C a⁻¹) = C a⁻¹ from b.commutes _), hv]
        apply Ideal.Quotient.eq.mpr
        apply Ideal.mem_span_singleton.mpr
        refine ⟨-C a⁻¹, ?_⟩
        change -(C a⁻¹ * Polynomial.aeval (X 0 : B) s) - X 1 =
          (C a * X 1 + Polynomial.aeval (X 0 : B) s) * -C a⁻¹
        have hab : (C a : B) * C a⁻¹ = 1 := by
          rw [← map_mul, mul_inv_cancel₀ ha, map_one]
        linear_combination (X 1 : B) * hab
    apply AlgHom.ext
    intro g
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ I g
    change inv (l (π z)) = π z
    rw [hl]
    exact DFunLike.congr_fun H z

private theorem affine_of_plane_slice_irreducible (s : ℂ[X])
    (hs : Irreducible (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) s)) :
    ∃ b c : ℂ, b ≠ 0 ∧ s = Polynomial.C b * Polynomial.X + Polynomial.C c := by
  classical
  let B := MvPolynomial (Fin 2) ℂ
  let j : ℂ[X] →ₐ[ℂ] B := Polynomial.aeval (X 0 : B)
  let t : B →ₐ[ℂ] ℂ[X] := aeval (fun _ => Polynomial.X)
  have ht : t.comp j = AlgHom.id ℂ _ := by
    apply Polynomial.algHom_ext
    change t (Polynomial.aeval (X 0 : B) Polynomial.X) = Polynomial.X
    simpa only [Polynomial.aeval_X] using
      (show t (X 0) = Polynomial.X from MvPolynomial.aeval_X _ _)
  have hj (z : ℂ[X]) : t (j z) = z := DFunLike.congr_fun ht z
  change Irreducible (j s) at hs
  have irr : Irreducible s := by
    refine irreducible_iff.mpr ⟨fun h => hs.not_isUnit (h.map j), ?_⟩
    intro f g he
    rcases hs.isUnit_or_isUnit ((congrArg j he).trans (map_mul j f g)) with h | h
    · exact Or.inl (hj f ▸ h.map t)
    · exact Or.inr (hj g ▸ h.map t)
  obtain ⟨a, ha⟩ : ∃ a : ℂ, s.IsRoot a := by
    by_contra hn
    have hempty (l : Multiset ℂ) (h : ∀ a ∈ l, False) : l = 0 := by
      induction l using Multiset.induction_on with
      | empty => rfl
      | cons a l _ => exact (h a (by simp)).elim
    have he : s.roots = 0 :=
      hempty _ (fun a h => hn ⟨a, (Polynomial.mem_roots irr.ne_zero).mp h⟩)
    have hfac : s = Polynomial.C s.leadingCoeff := by
      simpa [he] using (IsAlgClosed.splits s).eq_prod_roots
    have hu : IsUnit (Polynomial.C s.leadingCoeff : ℂ[X]) :=
      (isUnit_iff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr irr.ne_zero)).map Polynomial.C
    exact irr.not_isUnit (hfac.symm ▸ hu)
  obtain ⟨w, hw⟩ := Polynomial.dvd_iff_isRoot.mpr ha
  have huw := (irr.isUnit_or_isUnit hw).resolve_left (Polynomial.not_isUnit_X_sub_C a)
  obtain ⟨b, hb, hbw⟩ := Polynomial.isUnit_iff.mp huw
  refine ⟨b, -(a * b), isUnit_iff_ne_zero.mp hb, ?_⟩
  rw [hw, ← hbw, map_neg, map_mul]
  ring

set_option maxHeartbeats 1600000 in
theorem coordinate_of_univariate_linear_coefficient
    (k : ℂ[X]) (hk : k ≠ 0) (p : (ℂ[X])[X])
    (hF : QuotientIsPolynomialRing 3
      (Problem.planeCoeffHom k * X 2 + p.eval₂ Problem.planeCoeffHom (X 1))) :
    IsCoordinate 3 (Problem.planeCoeffHom k * X 2 + p.eval₂ Problem.planeCoeffHom (X 1)) := by
  let A := MvPolynomial (Fin 3) ℂ
  let B := MvPolynomial (Fin 2) ℂ
  let F : A := Problem.planeCoeffHom k * X 2 + p.eval₂ Problem.planeCoeffHom (X 1)
  let r (a : ℂ) : A →ₐ[ℂ] B := aeval (Fin.cases (C a) (fun i : Fin 2 => X i))
  have rx (a : ℂ) : r a (X 0) = C a := MvPolynomial.aeval_X _ _
  have ry (a : ℂ) : r a (X 1) = X 0 := MvPolynomial.aeval_X _ _
  have rz (a : ℂ) : r a (X 2) = X 1 := MvPolynomial.aeval_X _ _
  have coeff (a : ℂ) : (r a).toRingHom.comp Problem.planeCoeffHom =
      (C (σ := Fin 2)).comp (Polynomial.evalRingHom a) := by
    apply Polynomial.ringHom_ext
    · intro z
      change r a (Polynomial.aeval (X 0 : A) (Polynomial.C z)) = C ((Polynomial.C z).eval a)
      rw [Polynomial.aeval_C, Polynomial.eval_C]
      exact (r a).commutes z
    · change r a (Polynomial.aeval (X 0 : A) Polynomial.X) = C (Polynomial.X.eval a)
      rw [Polynomial.aeval_X, Polynomial.eval_X, rx]
  have slice (a : ℂ) : r a F =
      C (k.eval a) * X 1 + Polynomial.aeval (X 0 : B) (p.map (Polynomial.evalRingHom a)) := by
    have hk' : r a (Problem.planeCoeffHom k) = C (k.eval a) := DFunLike.congr_fun (coeff a) k
    change r a (Problem.planeCoeffHom k * X 2 + p.eval₂ Problem.planeCoeffHom (X 1)) = _
    rw [map_add, map_mul, hk', rz]
    apply congrArg (fun z : B => C (k.eval a) * X 1 + z)
    change (r a).toRingHom (p.eval₂ Problem.planeCoeffHom (X 1)) = _
    rw [Polynomial.hom_eval₂, coeff]
    change p.eval₂ (C.comp (Polynomial.evalRingHom a)) (r a (X 1)) =
      (p.map (Polynomial.evalRingHom a)).eval₂ (algebraMap ℂ B) (X 0)
    rw [ry, Polynomial.eval₂_map] <;> rfl
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : ℂ, k.eval a₀ ≠ 0 := by
    by_contra! h
    apply hk
    apply Polynomial.funext
    intro z
    simpa only [Polynomial.eval_zero] using h z
  have h₀ : QuotientIsPolynomialRing 2 (r a₀ F) := by
    rw [slice a₀]
    exact plane_graph_slice _ ha₀ _
  obtain ⟨d, hdp, hpd⟩ := Problem.inverse_mod_of_linear_fibers k hk p (by
    intro a ha
    have hir : Irreducible (r a F) :=
      irreducible_parallel_slices_of_polynomial_slice (m := 1) F hF a₀ h₀ a
    rw [slice a, (show k.eval a = 0 from ha), map_zero, zero_mul, zero_add] at hir
    exact affine_of_plane_slice_irreducible _ hir)
  exact Problem.coordinate_of_inverse_mod k hk p d hdp hpd
```
