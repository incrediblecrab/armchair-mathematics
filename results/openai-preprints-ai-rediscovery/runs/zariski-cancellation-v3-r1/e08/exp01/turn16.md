```lean
namespace PlaneDegreeReduction

noncomputable section

abbrev K := Polynomial ℂ
abbrev B := Polynomial K
abbrev Param := B →ₐ[ℂ] K

def inner : B := Polynomial.C Polynomial.X
def outer : B := Polynomial.X

def Straight (φ : Param) : Prop :=
  ∃ E : B ≃ₐ[ℂ] B, ∀ f, φ f = 0 ↔ Polynomial.X ∣ E f

private theorem pull (φ : Param) (σ : B ≃ₐ[ℂ] B)
    (h : Straight (φ.comp σ.toAlgHom)) : Straight φ := by
  obtain ⟨E, hE⟩ := h
  refine ⟨σ.symm.trans E, fun f => ?_⟩
  have H := hE (σ.symm f)
  change φ (σ (σ.symm f)) = 0 ↔ Polynomial.X ∣ E (σ.symm f) at H
  rwa [σ.apply_symm_apply] at H

private def swapHom : B →ₐ[ℂ] B :=
  Polynomial.eval₂AlgHom (Polynomial.aeval outer) inner (fun _ => Commute.all _ _)

private theorem swap_inner : swapHom inner = outer := by
  simp [inner, swapHom, Polynomial.eval₂AlgHom_apply]

private theorem swap_outer : swapHom outer = inner := by
  simp [outer, swapHom, Polynomial.eval₂AlgHom_apply]

private def swap : B ≃ₐ[ℂ] B := by
  have h : swapHom.comp swapHom = AlgHom.id ℂ B := by
    apply Polynomial.algHom_ext'
    · apply Polynomial.algHom_ext'
      · apply AlgHom.ext
        intro c
        exact (swapHom.comp swapHom).commutes c
      · change swapHom (swapHom inner) = inner
        rw [swap_inner, swap_outer]
    · change swapHom (swapHom outer) = outer
      rw [swap_outer, swap_inner]
  exact AlgEquiv.ofAlgHom swapHom swapHom h h

private def shift (p : K) : B ≃ₐ[ℂ] B :=
  (Polynomial.algEquivAevalXAddC p).restrictScalars ℂ

private theorem shift_outer (p : K) : shift p outer = outer + Polynomial.C p := by
  change Polynomial.algEquivAevalXAddC p Polynomial.X = _
  rw [Polynomial.algEquivAevalXAddC_apply, Polynomial.aeval_X]
  rfl

private theorem shift_inner (p : K) : shift p inner = inner := by
  change Polynomial.algEquivAevalXAddC p (Polynomial.C Polynomial.X) = _
  rw [Polynomial.algEquivAevalXAddC_apply, Polynomial.aeval_C]
  rfl

private theorem univar_unique (φ : K →ₐ[ℂ] K) :
    φ = Polynomial.aeval (φ Polynomial.X) := by
  apply Polynomial.algHom_ext'
  · apply AlgHom.ext
    intro c
    exact (φ.commutes c).trans ((Polynomial.aeval (φ Polynomial.X)).commutes c).symm
  · exact (Polynomial.aeval_X _).symm

private theorem deg_map (φ : K →ₐ[ℂ] K) (p : K) :
    (φ p).natDegree = p.natDegree * (φ Polynomial.X).natDegree := by
  conv_lhs => rw [univar_unique φ]
  change (p.comp (φ Polynomial.X)).natDegree = _
  exact Polynomial.natDegree_comp

private theorem as_const (p : K) (h : p.natDegree = 0) : Polynomial.C (p.coeff 0) = p := by
  ext j
  cases j with
  | zero => simp
  | succ j =>
    have hz : p.coeff (j + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    simp [hz]

private theorem zero_axis (φ : Param) (hs : Function.Surjective φ)
    (hy : φ outer = 0) : Straight φ := by
  let ψ : K →ₐ[ℂ] K := φ.comp Polynomial.CAlgHom
  have hdrop (f : B) : ψ (f.coeff 0) = φ f := qc_drop φ hy f
  obtain ⟨b, hb⟩ := hs Polynomial.X
  have hdeg := deg_map ψ (b.coeff 0)
  rw [hdrop, hb, Polynomial.natDegree_X] at hdeg
  have hnon : (ψ Polynomial.X).natDegree ≠ 0 := by
    intro hz
    simp [hz] at hdeg
  refine ⟨AlgEquiv.refl, fun f => ?_⟩
  change φ f = 0 ↔ Polynomial.X ∣ f
  constructor
  · intro hf
    have hz : ψ (f.coeff 0) = 0 := (hdrop f).trans hf
    have hdz := deg_map ψ (f.coeff 0)
    rw [hz, Polynomial.natDegree_zero] at hdz
    have hc := as_const (f.coeff 0) ((Nat.mul_eq_zero.mp hdz.symm).resolve_right hnon)
    have hsc : Polynomial.C ((f.coeff 0).coeff 0) = 0 :=
      ((ψ.commutes _).symm.trans (congrArg ψ hc)).trans hz
    have h0 : f.coeff 0 = 0 := hc.symm.trans hsc
    simpa [h0] using (Polynomial.X_dvd_sub_C (p := f))
  · rintro ⟨q, rfl⟩
    change φ (outer * q) = 0
    rw [map_mul, hy, zero_mul]

end
end PlaneDegreeReduction

#check Polynomial.natDegree_comp
#check Polynomial.natDegree_sub_lt
#check Polynomial.natDegree_sub_lt_of_degree_eq
#check Polynomial.leadingCoeff_C_mul
#check Polynomial.leadingCoeff_pow
#check Polynomial.natDegree_C_mul
#check Polynomial.leadingCoeff_ne_zero
#check Polynomial.degree_eq_natDegree
#check Polynomial.degree_sub_lt
#check Polynomial.eraseLead_add_monomial_natDegree_leadingCoeff
```
