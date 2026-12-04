```lean
open MvPolynomial

theorem exchange_axis_chart {S : Type*} [CommRing S] [Algebra ℂ S]
    (i j : Fin 2) (hij : i ≠ j) (Q : MvPolynomial (Fin 3) ℂ)
    (e : (MvPolynomial (Fin 3) ℂ ⧸ Ideal.span {X 0 - X i.succ * X j.succ * Q}) ≃ₐ[ℂ] S) :
    ∃ d : (S ⧸ Ideal.span {e (Ideal.Quotient.mk _ (X i.succ))}) ≃ₐ[ℂ]
        MvPolynomial (Fin 1) ℂ,
      d (Ideal.Quotient.mk _ (e (Ideal.Quotient.mk _ (X j.succ)))) = X 0 := by
  let F : MvPolynomial (Fin 3) ℂ := X 0 - X i.succ * X j.succ * Q
  let I := Ideal.span {F}
  let π := Ideal.Quotient.mkₐ ℂ I
  let q := e.toAlgHom.comp π
  let J := Ideal.span {q (X i.succ)}
  let p := Ideal.Quotient.mkₐ ℂ J
  let h := p.comp q
  let r : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] MvPolynomial (Fin 1) ℂ :=
    aeval (fun l => if l = j.succ then X 0 else 0)
  have rg (l : Fin 3) : r (X l) = (if l = j.succ then X 0 else 0) := aeval_X _ _
  have rz : r (X 0) = 0 := by simp [rg]
  have rx : r (X i.succ) = 0 := by simp [rg, hij]
  have ry : r (X j.succ) = X 0 := by simp [rg]
  have rF : r F = 0 := by simp only [F, map_sub, map_mul, rz, rx, zero_mul, sub_zero]
  have killI (v) (hv : v ∈ I) : r v = 0 := by
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hv
    rw [hu, map_mul, rF, zero_mul]
  let g := Ideal.Quotient.liftₐ I r killI
  have gπ (v) : g (π v) = r v :=
    DFunLike.congr_fun (Ideal.Quotient.liftₐ_comp I r killI) v
  let s := g.comp e.symm.toAlgHom
  have sq (v) : s (q v) = r v := by
    change g (e.symm (e (π v))) = r v
    rw [AlgEquiv.symm_apply_apply, gπ]
  have sx : s (q (X i.succ)) = 0 := (sq _).trans rx
  have killJ (v) (hv : v ∈ J) : s v = 0 := by
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hv
    rw [hu, map_mul, sx, zero_mul]
  let t := Ideal.Quotient.liftₐ J s killJ
  have tp (v) : t (p v) = s v :=
    DFunLike.congr_fun (Ideal.Quotient.liftₐ_comp J s killJ) v
  have th (v) : t (h v) = r v := (tp _).trans (sq v)
  have hx : h (X i.succ) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have hz : h (X 0) = 0 := by
    have H : π F = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    have hF : h F = 0 := by change p (e (π F)) = 0; rw [H, map_zero, map_zero]
    simpa only [F, map_sub, map_mul, hx, zero_mul, sub_zero] using hF
  let b : MvPolynomial (Fin 1) ℂ →ₐ[ℂ] (S ⧸ J) := aeval (fun _ => h (X j.succ))
  have by' : b (X 0) = h (X j.succ) := aeval_X _ _
  have tb : t.comp b = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext
    intro l
    fin_cases l
    change t (b (X 0)) = X 0
    rw [by', th, ry]
  have br : b.comp r = h := by
    apply MvPolynomial.algHom_ext
    intro l
    change b (r (X l)) = h (X l)
    have cases' : l = 0 ∨ l = i.succ ∨ l = j.succ := by
      fin_cases i <;> fin_cases j <;> fin_cases l <;> decide +revert
    rcases cases' with eq | eq | eq
    · rw [eq, rz, map_zero, hz]
    · rw [eq, rx, map_zero, hx]
    · rw [eq, ry, by']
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

theorem exchange_mate_generates (y : MvPolynomial (Fin 2) ℂ)
    (d : (MvPolynomial (Fin 2) ℂ ⧸ Ideal.span {y}) ≃ₐ[ℂ] MvPolynomial (Fin 1) ℂ)
    (hx : d (Ideal.Quotient.mk _ (X 1)) = X 0) :
    Function.Surjective (aeval ![y, X 1] :
      MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ) := by
  let t := d.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ (Ideal.span {y}))
  let inc := rename (R := ℂ) (Fin.succ : Fin 1 → Fin 2)
  have ti : t.comp inc = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    change t (rename Fin.succ (X 0)) = X 0
    rw [rename_X]
    exact hx
  let v := t (X 0)
  have hy : y ∣ X 0 - inc v := by
    apply Ideal.mem_span_singleton.mp
    apply Ideal.Quotient.eq.mp
    apply d.injective
    exact (DFunLike.congr_fun ti v).symm
  have hny : ¬ IsUnit y := by
    intro hu
    have hz : Ideal.Quotient.mk (Ideal.span {y}) y = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    have hh := hu.map t
    change IsUnit (d (Ideal.Quotient.mk _ y)) at hh
    rw [hz, map_zero] at hh
    exact not_isUnit_zero hh
  obtain ⟨φ, hφ⟩ := Problem.axis_affine_equiv (1 : ℂ) one_ne_zero v
  have hi : Irreducible (X 0 - inc v) := by
    simpa only [hφ, map_one, one_mul, inc] using
      (MulEquiv.irreducible_iff φ).mpr (prime_X (R := ℂ) (i := (0 : Fin 2))).irreducible
  obtain ⟨a, ha⟩ := hy
  have hd := (isUnit_iff_totalDegree_of_isReduced.mp
    ((hi.isUnit_or_isUnit ha).resolve_left hny)).2
  have hac := totalDegree_eq_zero_iff_eq_C.mp hd
  rw [hac] at ha
  let b : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ := aeval ![y, X 1]
  have b0 : b (X 0) = y := aeval_X _ _
  have b1 : b (X 1) = X 1 := aeval_X _ _
  have bi : b.comp inc = inc := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    change b (rename Fin.succ (X 0)) = rename Fin.succ (X 0)
    rw [rename_X]
    exact b1
  let z := X 0 * C (a.coeff 0) + inc v
  have bz : b z = X 0 := by
    change b (_ * _ + _) = X 0
    rw [map_add, map_mul, b0, show b (C (a.coeff 0)) = C (a.coeff 0) from b.commutes _,
      show b (inc v) = inc v from DFunLike.congr_fun bi v]
    exact (sub_eq_iff_eq_add.mp ha).symm
  let s : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ := aeval ![z, X 1]
  have s0 : s (X 0) = z := aeval_X _ _
  have s1 : s (X 1) = X 1 := aeval_X _ _
  have bs : b.comp s = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · exact (congrArg b s0).trans bz
    · exact (congrArg b s1).trans b1
  exact fun p => ⟨s p, DFunLike.congr_fun bs p⟩
```
