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

private theorem comp_surj (φ : Param) (hs : Function.Surjective φ)
    (σ : B ≃ₐ[ℂ] B) : Function.Surjective (φ.comp σ.toAlgHom) := by
  intro b
  obtain ⟨v, hv⟩ := hs b
  refine ⟨σ.symm v, ?_⟩
  change φ (σ (σ.symm v)) = b
  rwa [σ.apply_symm_apply]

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

private theorem scalar_axis (φ : Param) (hs : Function.Surjective φ)
    (hy : (φ outer).natDegree = 0) : Straight φ := by
  let c := (φ outer).coeff 0
  have hc : Polynomial.C c = φ outer := as_const _ hy
  have hcc : φ (Polynomial.C (Polynomial.C c)) = Polynomial.C c := φ.commutes c
  let σ := shift (-Polynomial.C c)
  apply pull φ σ
  apply zero_axis (φ.comp σ.toAlgHom) (comp_surj φ hs σ)
  change φ (shift (-Polynomial.C c) outer) = 0
  rw [shift_outer, map_add, map_neg, map_neg, hcc, hc, add_neg_cancel]

private def weight (φ : Param) := (φ inner).natDegree + (φ outer).natDegree

private theorem shear_decreases (φ : Param)
    (ha : 0 < (φ inner).natDegree) (hb : 0 < (φ outer).natDegree)
    (hd : (φ inner).natDegree ∣ (φ outer).natDegree) :
    ∃ σ : B ≃ₐ[ℂ] B, weight (φ.comp σ.toAlgHom) < weight φ := by
  let a := φ inner
  let b := φ outer
  change 0 < a.natDegree at ha
  change 0 < b.natDegree at hb
  obtain ⟨k, hk : b.natDegree = a.natDegree * k⟩ := hd
  have ha0 : a ≠ 0 := by rintro h; simp [h] at ha
  have hb0 : b ≠ 0 := by rintro h; simp [h] at hb
  let u := a ^ k
  have hu0 : u ≠ 0 := pow_ne_zero _ ha0
  have hul : u.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hu0
  let c := b.leadingCoeff / u.leadingCoeff
  have hc0 : c ≠ 0 := div_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hb0) hul
  let q := Polynomial.C c * u
  have hq0 : q ≠ 0 := mul_ne_zero (Polynomial.C_ne_zero.mpr hc0) hu0
  have hdeg : b.natDegree = q.natDegree := by
    rw [show q.natDegree = u.natDegree from Polynomial.natDegree_C_mul hc0]
    simpa only [u, Polynomial.natDegree_pow, Nat.mul_comm k] using hk
  have hlc : b.leadingCoeff = q.leadingCoeff := by
    simp [q, Polynomial.leadingCoeff_mul, c, hul]
  have hlt : (b - q).natDegree < b.natDegree := by
    by_cases hz : b - q = 0
    · simpa only [hz, Polynomial.natDegree_zero] using hb
    have he := Polynomial.degree_sub_lt_left
      ((Polynomial.degree_eq_natDegree hb0).trans
        ((congrArg (fun n : ℕ => (n : WithBot ℕ)) hdeg).trans
          (Polynomial.degree_eq_natDegree hq0).symm)) hb0 hlc
    rw [Polynomial.degree_eq_natDegree hz, Polynomial.degree_eq_natDegree hb0] at he
    exact_mod_cast he
  let p : K := Polynomial.C c * Polynomial.X ^ k
  have hcc : φ (Polynomial.C (Polynomial.C c)) = Polynomial.C c := φ.commutes c
  have hp : φ (Polynomial.C p) = q := by
    simp only [p, q, u, a, inner, map_mul, map_pow, hcc]
  refine ⟨shift (-p), ?_⟩
  change (φ (shift (-p) inner)).natDegree + (φ (shift (-p) outer)).natDegree <
    a.natDegree + b.natDegree
  rw [shift_inner, shift_outer, map_add, map_neg, map_neg, hp]
  change a.natDegree + (b + -q).natDegree < a.natDegree + b.natDegree
  rw [← sub_eq_add_neg]
  exact Nat.add_lt_add_left hlt _

def DegreeDivisibility : Prop :=
  ∀ φ : Param, Function.Surjective φ →
    0 < (φ inner).natDegree → 0 < (φ outer).natDegree →
      (φ inner).natDegree ∣ (φ outer).natDegree ∨ (φ outer).natDegree ∣ (φ inner).natDegree

theorem straight_of_degree_divisibility (hdiv : DegreeDivisibility)
    (φ : Param) (hs : Function.Surjective φ) : Straight φ := by
  suffices H : ∀ n : ℕ, ∀ ψ : Param, weight ψ = n → Function.Surjective ψ → Straight ψ from
    H _ φ rfl hs
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih
  have down (ψ : Param) (hn : weight ψ = n) (hψ : Function.Surjective ψ)
      (ha : 0 < (ψ inner).natDegree) (hb : 0 < (ψ outer).natDegree)
      (hd : (ψ inner).natDegree ∣ (ψ outer).natDegree) : Straight ψ := by
    obtain ⟨σ, hσ⟩ := shear_decreases ψ ha hb hd
    have hlt : weight (ψ.comp σ.toAlgHom) < n := by rwa [← hn]
    exact pull ψ σ (ih _ hlt _ rfl (comp_surj ψ hψ σ))
  intro ψ hn hψ
  let τ := ψ.comp swap.toAlgHom
  have hx : τ inner = ψ outer := congrArg ψ swap_inner
  have hy : τ outer = ψ inner := congrArg ψ swap_outer
  have hτ : Function.Surjective τ := comp_surj ψ hψ swap
  by_cases hb : (ψ outer).natDegree = 0
  · exact scalar_axis ψ hψ hb
  by_cases ha : (ψ inner).natDegree = 0
  · exact pull ψ swap (scalar_axis τ hτ (by rw [hy, ha]))
  rcases hdiv ψ hψ (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb) with hd | hd
  · exact down ψ hn hψ (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb) hd
  · have hnτ : weight τ = n := by
      change (τ inner).natDegree + (τ outer).natDegree = n
      rw [hx, hy, Nat.add_comm]
      exact hn
    exact pull ψ swap (down τ hnτ hτ
      (by rw [hx]; exact Nat.pos_of_ne_zero hb)
      (by rw [hy]; exact Nat.pos_of_ne_zero ha)
      (by rwa [hx, hy]))

theorem embedded_line_of_degree_divisibility (hdiv : DegreeDivisibility)
    (φ : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] K) (hs : Function.Surjective φ) :
    ∃ E : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] B, ∀ f, φ f = 0 ↔ Polynomial.X ∣ E f := by
  let D : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] B :=
    (MvPolynomial.finSuccEquiv ℂ 1).trans
      (Polynomial.mapAlgEquiv (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)))
  obtain ⟨E, hE⟩ := straight_of_degree_divisibility hdiv (φ.comp D.symm.toAlgHom)
    (hs.comp D.symm.surjective)
  refine ⟨D.trans E, fun f => ?_⟩
  have h := hE (D f)
  change φ (D.symm (D f)) = 0 ↔ Polynomial.X ∣ E (D f) at h
  rwa [D.symm_apply_apply] at h

end
end PlaneDegreeReduction
```
