```lean
open MvPolynomial

set_option maxHeartbeats 800000 in
theorem notP_of_critical_common_divisor {m r : ℕ}
    (q : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] MvPolynomial (Fin m) ℂ)
    (hq : Function.Surjective q)
    (b : MvPolynomial (Fin m) ℂ →ₐ[ℂ] MvPolynomial (Fin (m + 1)) ℂ)
    (F : MvPolynomial (Fin (m + 1)) ℂ) (hdeg : 0 < F.totalDegree)
    (hdiv : ∀ j, F ∣ X j - b (q (X j)))
    (z : Fin (m + 1) → ℂ) (c : ℂ)
    (U V : Fin r → MvPolynomial (Fin (m + 1)) ℂ)
    (hF : F = C c + ∑ j, U j * V j)
    (hU : ∀ j, eval z (U j) = 0) (hV : ∀ j, eval z (V j) = 0) :
    ¬ P := by
  classical
  let I := Ideal.span ({F} : Set (MvPolynomial (Fin (m + 1)) ℂ))
  let p := Ideal.Quotient.mkₐ ℂ I
  have hp : (p.comp b).comp q = p := by
    apply MvPolynomial.algHom_ext
    intro j
    change p (b (q (X j))) = p (X j)
    exact (Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr (hdiv j))).symm
  have dvd_ker (g : MvPolynomial (Fin (m + 1)) ℂ) (hg : q g = 0) : F ∣ g := by
    have h : p (b (q g)) = p g := DFunLike.congr_fun hp g
    simp only [hg, map_zero] at h
    exact Ideal.mem_span_singleton.mp
      (show g ∈ I from Ideal.Quotient.eq_zero_iff_mem.mp h.symm)
  have hninj : ¬ Function.Injective q := by
    intro hi
    have h := (AlgEquiv.ofBijective q ⟨hi, hq⟩).trdeg_eq
    have dim (k : ℕ) : Algebra.trdeg ℂ (MvPolynomial (Fin k) ℂ) = (k : Cardinal) := by
      simpa only [Cardinal.mk_fin] using
        (IsTranscendenceBasis.mvPolynomial (Fin k) ℂ).cardinalMk_eq_trdeg.symm
    rw [dim (m + 1), dim m] at h
    have : m + 1 = m := by exact_mod_cast h
    omega
  -- If q F were nonzero, division by F would preserve its kernel and lower degree.
  have hqF : q F = 0 := by
    by_contra hf
    apply hninj
    apply (injective_iff_map_eq_zero q).2
    intro g hg
    suffices descend : ∀ d : ℕ, ∀ t : MvPolynomial (Fin (m + 1)) ℂ,
        t.totalDegree = d → q t = 0 → t = 0 from descend _ g rfl hg
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro t htd ht
      by_contra ht0
      obtain ⟨u, hu⟩ := dvd_ker t ht
      have hu0 : u ≠ 0 := fun e => ht0 (by rw [hu, e, mul_zero])
      have hf0 : F ≠ 0 := fun e => ht0 (by rw [hu, e, zero_mul])
      have hd := congrArg MvPolynomial.totalDegree hu
      rw [totalDegree_mul_of_isDomain hf0 hu0] at hd
      rw [hu, map_mul] at ht
      exact hu0 (ih u.totalDegree (by omega) u rfl ((mul_eq_zero.mp ht).resolve_left hf))
  have kill (g : MvPolynomial (Fin (m + 1)) ℂ) (hg : g ∈ I) : q g = 0 := by
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp hg
    rw [ht, map_mul, hqF, zero_mul]
  let l := Ideal.Quotient.liftₐ I q kill
  have hl (g) : l (p g) = q g :=
    DFunLike.congr_fun (Ideal.Quotient.liftₐ_comp I q kill) g
  have hbij : Function.Bijective l := by
    constructor
    · intro x y he
      obtain ⟨v, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ I x
      obtain ⟨w, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ I y
      change l (p v) = l (p w) at he
      rw [hl, hl] at he
      apply Ideal.Quotient.eq.mpr
      apply Ideal.mem_span_singleton.mpr
      apply dvd_ker
      rw [map_sub, he, sub_self]
    · intro y
      obtain ⟨g, rfl⟩ := hq y
      exact ⟨p g, hl g⟩
  intro hP
  obtain ⟨e, i, he⟩ := hP (m + 1) (by omega) F ⟨AlgEquiv.ofBijective l hbij⟩
  let v := (eval z).comp e.toAlgHom.toRingHom
  have hv (t : MvPolynomial (Fin (m + 1)) ℂ) : v (e.symm t) = eval z t := by
    change eval z (e (e.symm t)) = eval z t
    rw [AlgEquiv.apply_symm_apply]
  have hterm (j : Fin r) :
      v (pderiv i (e.symm (U j) * e.symm (V j))) = 0 := by
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, hv, hU, hV,
      zero_mul, mul_zero, add_zero]
  have hc : e.symm (C c) = C c := e.symm.commutes c
  have hid : X i = C c + ∑ j, e.symm (U j) * e.symm (V j) := by
    calc
      X i = e.symm F := by rw [← he, AlgEquiv.symm_apply_apply]
      _ = _ := by simp only [hF, map_add, hc, map_sum, map_mul]
  have hx : v (pderiv i (X i)) = 1 := by
    first | simpa [MvPolynomial.pderiv_X] | simp
  have hc₀ : v (pderiv i (C c)) = 0 := by simp
  have h := congrArg (fun t : MvPolynomial (Fin (m + 1)) ℂ => v (pderiv i t)) hid
  have : (1 : ℂ) = 0 := by
    simpa only [hx, map_add, map_sum, hc₀, hterm, Finset.sum_const_zero, add_zero] using h
  exact one_ne_zero this
```
