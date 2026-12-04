```lean
open MvPolynomial

theorem exchange_first_axis_chart {S : Type*} [CommRing S] [Algebra ℂ S]
    (Q : MvPolynomial (Fin 3) ℂ)
    (e : (MvPolynomial (Fin 3) ℂ ⧸ Ideal.span {X 0 - X 1 * X 2 * Q}) ≃ₐ[ℂ] S) :
    ∃ d : (S ⧸ Ideal.span {e (Ideal.Quotient.mk _ (X 1))}) ≃ₐ[ℂ]
        MvPolynomial (Fin 1) ℂ,
      d (Ideal.Quotient.mk _ (e (Ideal.Quotient.mk _ (X 2)))) = X 0 := by
  let F : MvPolynomial (Fin 3) ℂ := X 0 - X 1 * X 2 * Q
  let I := Ideal.span {F}
  let π := Ideal.Quotient.mkₐ ℂ I
  let q := e.toAlgHom.comp π
  let J := Ideal.span {q (X 1)}
  let p := Ideal.Quotient.mkₐ ℂ J
  let h := p.comp q
  let r : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] MvPolynomial (Fin 1) ℂ := aeval ![0, 0, X 0]
  have rz : r (X 0) = 0 := aeval_X _ _
  have rx : r (X 1) = 0 := aeval_X _ _
  have ry : r (X 2) = X 0 := aeval_X _ _
  have rF : r F = 0 := by simp only [F, map_sub, map_mul, rz, rx, zero_mul, sub_zero]
  have kills {A B : Type*} [CommRing A] [CommRing B]
      (f : A →+* B) (a : A) (ha : f a = 0) (v : A) (hv : v ∈ Ideal.span {a}) :
      f v = 0 := by
    obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton.mp hv
    rw [map_mul, ha, zero_mul]
  let g := Ideal.Quotient.liftₐ I r (kills r.toRingHom F rF)
  have gπ (v) : g (π v) = r v :=
    DFunLike.congr_fun (Ideal.Quotient.liftₐ_comp I r (kills r.toRingHom F rF)) v
  let s := g.comp e.symm.toAlgHom
  have sq (v) : s (q v) = r v := by
    change g (e.symm (e (π v))) = r v
    rw [AlgEquiv.symm_apply_apply, gπ]
  have sx : s (q (X 1)) = 0 := (sq _).trans rx
  let t := Ideal.Quotient.liftₐ J s (kills s.toRingHom _ sx)
  have tp (v) : t (p v) = s v :=
    DFunLike.congr_fun (Ideal.Quotient.liftₐ_comp J s (kills s.toRingHom _ sx)) v
  have th (v) : t (h v) = r v := (tp _).trans (sq v)
  have hx : h (X 1) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have hz : h (X 0) = 0 := by
    have H : π F = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    have hF : h F = 0 := by change p (e (π F)) = 0; rw [H, map_zero, map_zero]
    simpa only [F, map_sub, map_mul, hx, zero_mul, sub_zero] using hF
  let b : MvPolynomial (Fin 1) ℂ →ₐ[ℂ] (S ⧸ J) := aeval (fun _ => h (X 2))
  have by' : b (X 0) = h (X 2) := aeval_X _ _
  have tb : t.comp b = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    change t (b (X 0)) = X 0
    rw [by', th, ry]
  have br : b.comp r = h := by
    apply MvPolynomial.algHom_ext
    intro i
    change b (r (X i)) = h (X i)
    fin_cases i
    · rw [rz, map_zero, hz]
    · rw [rx, map_zero, hx]
    · rw [ry, by']
  have hs : Function.Surjective h :=
    (Ideal.Quotient.mkₐ_surjective ℂ J).comp (e.surjective.comp (Ideal.Quotient.mkₐ_surjective ℂ I))
  have bt : b.comp t = AlgHom.id ℂ _ := by
    apply AlgHom.ext
    intro v
    obtain ⟨w, rfl⟩ := hs v
    change b (t (h w)) = h w
    rw [th]
    exact DFunLike.congr_fun br w
  exact ⟨AlgEquiv.ofAlgHom t b tb bt, (th _).trans ry⟩
```
