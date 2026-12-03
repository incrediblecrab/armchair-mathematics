```lean
open MvPolynomial

private theorem fa_fix_axis {σ : Type} {t : σ}
    (H : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ ℂ) (ht : H (X t) = X t)
    (p : Polynomial ℂ) :
    H (Polynomial.aeval (X t) p) = Polynomial.aeval (X t) p := by
  let T : Polynomial ℂ →ₐ[ℂ] MvPolynomial σ ℂ := Polynomial.aeval (X t)
  have h : H.comp T = T := by
    apply Polynomial.algHom_ext'
    · apply AlgHom.ext
      intro c
      change H (T (Polynomial.C c)) = T (Polynomial.C c)
      have hc : T (Polynomial.C c) = C c := T.commutes c
      rw [hc]
      exact H.commutes c
    · change H (T Polynomial.X) = T Polynomial.X
      rwa [show T Polynomial.X = X t from Polynomial.aeval_X _]
  exact DFunLike.congr_fun h p

private theorem fa_shear {σ : Type} (k : σ) (v : MvPolynomial σ ℂ)
    (hv : ∀ H : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ ℂ,
      (∀ j, j ≠ k → H (X j) = X j) → H v = v) :
    ∃ E : MvPolynomial σ ℂ ≃ₐ[ℂ] MvPolynomial σ ℂ,
      (∀ j, j ≠ k → E (X j) = X j) ∧ E (X k) = X k - v := by
  classical
  let S := MvPolynomial σ ℂ
  let F : S →ₐ[ℂ] S := aeval fun j => if j = k then X k - v else X j
  let G : S →ₐ[ℂ] S := aeval fun j => if j = k then X k + v else X j
  have hFX (j : σ) : F (X j) = (if j = k then X k - v else X j) :=
    MvPolynomial.aeval_X _ _
  have hGX (j : σ) : G (X j) = (if j = k then X k + v else X j) :=
    MvPolynomial.aeval_X _ _
  have hF (j : σ) (h : j ≠ k) : F (X j) = X j := (hFX j).trans (if_neg h)
  have hG (j : σ) (h : j ≠ k) : G (X j) = X j := (hGX j).trans (if_neg h)
  have hFk : F (X k) = X k - v := (hFX k).trans (if_pos rfl)
  have hGk : G (X k) = X k + v := (hGX k).trans (if_pos rfl)
  have hFG : F.comp G = AlgHom.id ℂ S := by
    apply MvPolynomial.algHom_ext
    intro j
    change F (G (X j)) = X j
    by_cases hj : j = k
    · subst j
      rw [hGk, map_add, hFk, hv F hF, sub_add_cancel]
    · rw [hG j hj, hF j hj]
  have hGF : G.comp F = AlgHom.id ℂ S := by
    apply MvPolynomial.algHom_ext
    intro j
    change G (F (X j)) = X j
    by_cases hj : j = k
    · subst j
      rw [hFk, map_sub, hGk, hv G hG, add_sub_cancel_right]
    · rw [hF j hj, hG j hj]
  exact ⟨AlgEquiv.ofAlgHom F G hFG hGF, hF, hFk⟩

private theorem fa_row_step {σ : Type} [Fintype σ] [DecidableEq σ]
    (t k : σ) (htk : t ≠ k) (b : Polynomial ℂ) (a : σ → Polynomial ℂ) :
    ∃ E : MvPolynomial σ ℂ ≃ₐ[ℂ] MvPolynomial σ ℂ,
      E (Polynomial.aeval (X t) b + ∑ j, Polynomial.aeval (X t) (a j) * X j) =
        Polynomial.aeval (X t) b +
          ∑ j, Polynomial.aeval (X t) (if j = k then a k else a j % a k) * X j := by
  let S := MvPolynomial σ ℂ
  let T : Polynomial ℂ →ₐ[ℂ] S := Polynomial.aeval (X t)
  let U := (Finset.univ : Finset σ).erase k
  let off := fun f : σ → Polynomial ℂ => ∑ j ∈ U, T (f j) * X j
  let Q := fun j => a j / a k
  let u := fun j => if j = k then a k else a j % a k
  have fixOff (H : S →ₐ[ℂ] S) (hH : ∀ j, j ≠ k → H (X j) = X j)
      (f : σ → Polynomial ℂ) : H (off f) = off f := by
    dsimp only [off]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [map_mul, show H (T (f j)) = T (f j) from fa_fix_axis H (hH t htk) _,
      hH j (Finset.mem_erase.mp hj).1]
  obtain ⟨E, hE, hEk⟩ := fa_shear k (off Q) (fun H hH => fixOff H hH Q)
  have fixT (p : Polynomial ℂ) : E (T p) = T p :=
    fa_fix_axis E.toAlgHom (hE t htk) p
  have hOff : E (off a) = off a := fixOff E.toAlgHom hE a
  have sep (f : σ → Polynomial ℂ) :
      (∑ j, T (f j) * X j) = off f + T (f k) * X k :=
    (Finset.sum_erase_add (s := Finset.univ) (fun j => T (f j) * X j)
      (Finset.mem_univ k)).symm
  have hu : off u = off a - T (a k) * off Q := by
    dsimp only [off]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
    have hm : a j % a k + a k * Q j = a j := EuclideanDomain.mod_add_div _ _
    have he := congrArg T hm
    rw [map_add, map_mul] at he
    rw [show u j = a j % a k from if_neg hjk]
    linear_combination (X j) * he
  refine ⟨E, ?_⟩
  change E (T b + ∑ j, T (a j) * X j) = T b + ∑ j, T (u j) * X j
  rw [sep a, sep u, map_add, fixT b, map_add, hOff, map_mul, fixT (a k), hEk,
    hu, show u k = a k by simp [u]]
  ring

private theorem fa_axis_dvd {σ : Type} (t : σ) (z : ℂ) (p : Polynomial ℂ) :
    (X t - C z : MvPolynomial σ ℂ) ∣ Polynomial.aeval (X t) p - C (p.eval z) := by
  let T : Polynomial ℂ →ₐ[ℂ] MvPolynomial σ ℂ := Polynomial.aeval (X t)
  have hd : Polynomial.X - Polynomial.C z ∣ p - Polynomial.C (p.eval z) :=
    Polynomial.dvd_iff_isRoot.mpr (by simp [Polynomial.IsRoot])
  have hC (c : ℂ) : T (Polynomial.C c) = C c := T.commutes c
  have hX : T Polynomial.X = X t := Polynomial.aeval_X _
  simpa only [RingHom.coe_coe, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    map_sub, hC, hX] using (map_dvd T.toRingHom hd)

private theorem fa_cancel_factor {n : ℕ} {A : Type} [CommRing A] [Algebra ℂ A]
    (e : Polynomial A ≃ₐ[ℂ] MvPolynomial (Fin (n+1)) ℂ)
    (t : Fin (n+1)) (z c : ℂ) (hd : X t - C z ∣ e Polynomial.X - C c) :
    Nonempty (A ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ) := by
  let ρ : A →+* MvPolynomial (Fin (n+1)) ℂ := e.toAlgHom.toRingHom.comp Polynomial.C
  have hρ : Function.Injective ρ := e.injective.comp Polynomial.C_injective
  letI : IsDomain A := Function.Injective.isDomain ρ hρ
  have hi : Irreducible (e Polynomial.X - C c) := by
    have hc : e (Polynomial.C (algebraMap ℂ A c)) = C c := e.commutes c
    rw [← hc, ← map_sub]
    exact (MulEquiv.irreducible_iff e.toMulEquiv).mpr (Polynomial.irreducible_X_sub_C _)
  have hn : ¬ IsUnit (X t - C z : MvPolynomial (Fin (n+1)) ℂ) := by
    intro h
    have hh := h.map (eval (fun _ : Fin (n+1) => z))
    simp at hh
  obtain ⟨q, hq⟩ := hd
  have hu : IsUnit q := (hi.isUnit_or_isUnit hq).resolve_left hn
  have hq0 : q.totalDegree = 0 := by
    obtain ⟨u, rfl⟩ := hu
    have h := totalDegree_mul_of_isDomain u.ne_zero (u⁻¹).ne_zero
    simp at h
    omega
  have hx : (X t - C z : MvPolynomial (Fin (n+1)) ℂ).totalDegree ≤ 1 :=
    (totalDegree_sub _ _).trans (by simp)
  have he : e Polynomial.X = (X t - C z) * q + C c := by rw [← hq, sub_add_cancel]
  apply cancellation_of_quadratic_slice n A e
  rw [he]
  refine (totalDegree_add _ _).trans (max_le ?_ (by simp))
  exact (totalDegree_mul _ _).trans (by omega)

private theorem fa_cancel_single {n : ℕ} {A : Type} [CommRing A] [Algebra ℂ A]
    (e : Polynomial A ≃ₐ[ℂ] MvPolynomial (Fin (n+1)) ℂ)
    (t k : Fin (n+1)) (htk : t ≠ k) (b d : Polynomial ℂ) (hd : d ≠ 0)
    (hs : e Polynomial.X = Polynomial.aeval (X t) b + Polynomial.aeval (X t) d * X k) :
    Nonempty (A ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ) := by
  let S := MvPolynomial (Fin (n+1)) ℂ
  let T : Polynomial ℂ →ₐ[ℂ] S := Polynomial.aeval (X t)
  change e Polynomial.X = T b + T d * X k at hs
  by_cases h0 : d.natDegree = 0
  · let c := d.coeff 0
    have hdc : d = Polynomial.C c := Polynomial.eq_C_of_natDegree_eq_zero h0
    have hc : c ≠ 0 := by
      intro hz
      exact hd (hdc.trans (by rw [hz, map_zero]))
    have hTd : T d = C c := hdc ▸ T.commutes c
    let v : S := C c⁻¹ * T b
    obtain ⟨G, hG, hGk⟩ := fa_shear k v (by
      intro H hH
      change H (C c⁻¹ * T b) = C c⁻¹ * T b
      rw [map_mul, show H (C c⁻¹) = C c⁻¹ from H.commutes _,
        show H (T b) = T b from fa_fix_axis H (hH t htk) b])
    have hGb : G (T b) = T b := fa_fix_axis G.toAlgHom (hG t htk) b
    have hOne : (C c : S) * C c⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hc, map_one]
    have hshape : (e.trans G) Polynomial.X = C c * X k := by
      change G (e Polynomial.X) = C c * X k
      rw [hs, hTd, map_add, hGb, map_mul, show G (C c) = C c from G.commutes c, hGk]
      change T b + C c * (X k - (C c⁻¹ * T b)) = C c * X k
      rw [mul_sub, ← mul_assoc, hOne, one_mul]
      ring
    apply cancellation_of_quadratic_slice n A (e.trans G)
    rw [hshape]
    exact (totalDegree_mul _ _).trans (by simp)
  · have hdeg : d.degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree hd]
      exact_mod_cast h0
    obtain ⟨z, hz⟩ : ∃ z : ℂ, d.IsRoot z := IsAlgClosed.exists_root d hdeg
    have hval : d.eval z = 0 := hz
    have hdiv : X t - C z ∣ T d := by simpa [hval, T] using fa_axis_dvd t z d
    apply fa_cancel_factor e t z (b.eval z)
    rw [hs, add_sub_right_comm]
    exact dvd_add (fa_axis_dvd t z b) (dvd_mul_of_dvd_left hdiv _)

theorem cancellation_of_slice_affine_over_one_variable {n : ℕ} {A : Type}
    [CommRing A] [Algebra ℂ A] (e : Polynomial A ≃ₐ[ℂ] MvPolynomial (Fin (n+1)) ℂ)
    (t : Fin (n+1)) (b : Polynomial ℂ) (a : Fin (n+1) → Polynomial ℂ) (hat : a t = 0)
    (hs : e Polynomial.X = Polynomial.aeval (X t) b +
      ∑ j, Polynomial.aeval (X t) (a j) * X j) :
    Nonempty (A ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ) := by
  classical
  let I := Fin (n+1)
  let S := MvPolynomial I ℂ
  let T : Polynomial ℂ →ₐ[ℂ] S := Polynomial.aeval (X t)
  have go (m : ℕ) : ∀ (v : I → Polynomial ℂ) (k : I) (E : Polynomial A ≃ₐ[ℂ] S),
      v t = 0 → v k ≠ 0 → (v k).natDegree = m →
      E Polynomial.X = T b + ∑ j, T (v j) * X j →
      Nonempty (A ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ) := by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro v k E hvt hvk hm he
      have htk : t ≠ k := fun h => hvk ((congrArg v h).symm.trans hvt)
      let u := fun j => if j = k then v k else v j % v k
      obtain ⟨F, hF⟩ := fa_row_step t k htk b v
      let E' := E.trans F
      have he' : E' Polynomial.X = T b + ∑ j, T (u j) * X j := by
        change F (E Polynomial.X) = _
        rw [he]
        exact hF
      have hut : u t = 0 := by simp [u, htk, hvt]
      by_cases hj : ∃ j, j ≠ k ∧ u j ≠ 0
      · obtain ⟨j, hjk, huj⟩ := hj
        have hr : v j % v k ≠ 0 := by simpa [u, hjk] using huj
        have hl : (v j % v k).degree < (v k).degree := by
          first
          | exact Polynomial.degree_mod_lt _ hvk
          | exact Polynomial.degree_mod_lt _ _ hvk
          | exact EuclideanDomain.mod_lt _ hvk
          | exact Polynomial.mod_lt _ hvk
          | exact?
        rw [Polynomial.degree_eq_natDegree hr, Polynomial.degree_eq_natDegree hvk] at hl
        have hl' : (v j % v k).natDegree < (v k).natDegree := by
          first | exact WithBot.coe_lt_coe.mp hl | exact_mod_cast hl
        have hlt : (u j).natDegree < m := by
          simpa only [u, if_neg hjk, hm] using hl'
        exact ih (u j).natDegree hlt u j E' hut huj rfl he'
      · have hoff (j : I) (hjk : j ≠ k) : u j = 0 := by
          by_contra hn
          exact hj ⟨j, hjk, hn⟩
        have hsum : (∑ j, T (u j) * X j) = T (u k) * X k := by
          refine Finset.sum_eq_single k ?_ ?_
          · intro j _ hjk
            rw [hoff j hjk, map_zero, zero_mul]
          · intro hk
            exact (hk (Finset.mem_univ k)).elim
        apply fa_cancel_single E' t k htk b (v k) hvk
        change E' Polynomial.X = T b + T (v k) * X k
        simpa only [hsum, show u k = v k from if_pos rfl] using he'
  by_cases hn : ∃ k, a k ≠ 0
  · obtain ⟨k, hk⟩ := hn
    exact go _ a k e hat hk rfl hs
  · have hz (j : I) : a j = 0 := by
      by_contra hj
      exact hn ⟨j, hj⟩
    apply fa_cancel_factor e t 0 (b.eval 0)
    simpa only [hs, hz, map_zero, zero_mul, Finset.sum_const_zero, add_zero] using
      (fa_axis_dvd t 0 b)
```
