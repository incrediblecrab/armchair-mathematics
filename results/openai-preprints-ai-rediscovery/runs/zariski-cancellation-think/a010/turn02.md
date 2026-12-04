```lean
section

local notation "Cp" => Polynomial.C
local notation "Xp" => Polynomial.X

private theorem hp_factor_of_constant {R : Type} [CommRing R] [IsDomain R]
    {p : Polynomial R} {a : R} (ha : a ≠ 0) (h : p ∣ Cp a) :
    p = Cp (p.coeff 0) := by
  obtain ⟨q, hq⟩ := h
  have hn : p * q ≠ 0 := by rw [← hq]; simpa using ha
  have hp : p ≠ 0 := by rintro rfl; simp at hn
  have hq' : q ≠ 0 := by rintro rfl; simp at hn
  have hd := congrArg Polynomial.natDegree hq
  rw [Polynomial.natDegree_C, Polynomial.natDegree_mul hp hq'] at hd
  exact Polynomial.eq_C_of_natDegree_eq_zero (by omega)

set_option maxHeartbeats 1200000 in
theorem cancellation_of_one_hyperplane_projection
    {A B : Type} [CommRing A] [IsDomain A] [Algebra ℂ A]
    [CommRing B] [IsDomain B] [Algebra ℂ B]
    (e : Polynomial A ≃ₐ[ℂ] Polynomial B)
    (hstable : ∀ a : A, ∃ a₀ : A, e (Cp a₀) = Cp ((e (Cp a)).coeff 0)) :
    Nonempty (A ≃ₐ[ℂ] B) := by
  classical
  let I : A →ₐ[ℂ] Polynomial B := e.toAlgHom.comp Polynomial.CAlgHom
  let f : A →ₐ[ℂ] B := (qc_cc B).comp I
  let g : B →ₐ[ℂ] A :=
    (qc_cc A).comp (e.symm.toAlgHom.comp Polynomial.CAlgHom)
  by_cases hall : ∀ a : A, e (Cp a) = Cp (f a)
  · have hn : e Xp ≠ Cp ((e Xp).coeff 0) := by
      intro hx
      let G : Polynomial A →ₐ[ℂ] Polynomial B :=
        Polynomial.CAlgHom.comp ((qc_cc B).comp e.toAlgHom)
      have hG : G = e.toAlgHom := by
        apply Polynomial.algHom_ext'
        · apply AlgHom.ext
          intro a
          exact (hall a).symm
        · exact hx.symm
      have h := DFunLike.congr_fun hG (e.symm Xp)
      change Cp ((e (e.symm Xp)).coeff 0) = e (e.symm Xp) at h
      rw [e.apply_symm_apply] at h
      have hd := congrArg Polynomial.natDegree h
      simp at hd
    have hback (b : B) : e.symm (Cp b) = Cp (g b) := by
      by_contra hh
      have hb : b - f (g b) ≠ 0 := by
        intro hz
        apply hh
        apply e.injective
        rw [e.apply_symm_apply, hall]
        exact congrArg (fun z : B => Cp z) (sub_eq_zero.mp hz)
      obtain ⟨q, hq⟩ := Polynomial.X_dvd_sub_C (p := e.symm (Cp b))
      change e.symm (Cp b) - Cp (g b) = Xp * q at hq
      apply hn
      apply hp_factor_of_constant hb
      refine ⟨e q, ?_⟩
      calc
        Cp (b - f (g b)) = e (e.symm (Cp b) - Cp (g b)) := by
          simp only [map_sub, e.apply_symm_apply, hall]
        _ = e Xp * e q := by rw [hq, map_mul]
    refine ⟨AlgEquiv.ofBijective f ⟨?_, ?_⟩⟩
    · intro a a' h
      apply Polynomial.C_injective
      apply e.injective
      exact (hall a).trans ((congrArg (fun z : B => Cp z) h).trans (hall a').symm)
    · intro b
      refine ⟨g b, ?_⟩
      apply Polynomial.C_injective
      calc
        Cp (f (g b)) = e (Cp (g b)) := (hall _).symm
        _ = Cp b := by rw [← hback, e.apply_symm_apply]
  obtain ⟨a₁, ha₁⟩ := Classical.not_forall.mp hall
  obtain ⟨u, hu⟩ : ∃ u : A, e (Cp u) = Xp := by
    obtain ⟨a₀, ha₀⟩ := hstable a₁
    change e (Cp a₀) = Cp (f a₁) at ha₀
    have hne : a₁ - a₀ ≠ 0 := by
      intro h
      exact ha₁ ((congrArg (fun z : A => e (Cp z)) (sub_eq_zero.mp h)).trans ha₀)
    obtain ⟨q, hq⟩ := Polynomial.X_dvd_sub_C (p := e (Cp a₁))
    change e (Cp a₁) - Cp (f a₁) = Xp * q at hq
    have hd : e.symm Xp ∣ Cp (a₁ - a₀) := by
      refine ⟨e.symm q, e.injective ?_⟩
      rw [map_sub, map_sub, ha₀, hq, map_mul, e.apply_symm_apply, e.apply_symm_apply]
    have hc := hp_factor_of_constant hne hd
    exact ⟨_, by rw [← hc, e.apply_symm_apply]⟩
  let T : Subalgebra ℂ B := f.range
  let f' : A →ₐ[ℂ] T := f.codRestrict T (fun a => ⟨a, rfl⟩)
  have liftC (t : T) : e (Cp (g (t : B))) = Cp (t : B) := by
    obtain ⟨a, ha⟩ := t.property
    change f a = (t : B) at ha
    obtain ⟨z, hz⟩ := hstable a
    change e (Cp z) = Cp (f a) at hz
    rw [ha] at hz
    change e (Cp ((e.symm (Cp (t : B))).coeff 0)) = Cp (t : B)
    rw [← hz, e.symm_apply_apply, Polynomial.coeff_C_zero]
  let H : Polynomial T →ₐ[ℂ] A :=
    Polynomial.eval₂AlgHom (g.comp T.val) u (fun _ => Commute.all _ _)
  have HC (t : T) : H (Cp t) = g t := by simp [H, Polynomial.eval₂AlgHom_apply]
  have HX : H Xp = u := by simp [H, Polynomial.eval₂AlgHom_apply]
  have hm : (I.comp H).toRingHom = Polynomial.mapRingHom T.val.toRingHom := by
    apply Polynomial.ringHom_ext
    · intro t
      change e (Cp (H (Cp t))) = (Cp t).map T.val.toRingHom
      rw [HC, liftC, Polynomial.map_C] <;> rfl
    · change e (Cp (H Xp)) = Polynomial.map T.val.toRingHom (Polynomial.X : Polynomial T)
      rw [HX, hu, Polynomial.map_X]
  have injH : Function.Injective H := by
    intro p q h
    have he : p.map T.val.toRingHom = q.map T.val.toRingHom :=
      (DFunLike.congr_fun hm p).symm.trans
        ((congrArg I h).trans (DFunLike.congr_fun hm q))
    apply Polynomial.ext
    intro i
    apply Subtype.ext
    change T.val.toRingHom (p.coeff i) = T.val.toRingHom (q.coeff i)
    simpa only [Polynomial.coeff_map] using congrArg (fun r : Polynomial B => r.coeff i) he
  have surH : ∀ d : ℕ, ∀ a : A, (e (Cp a)).natDegree = d → ∃ p, H p = a := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro a hd
      let t := f' a
      have ht : e (Cp (H (Cp t))) = Cp (f a) :=
        (congrArg (fun z : A => e (Cp z)) (HC t)).trans (liftC t)
      by_cases h : e (Cp a) = Cp (f a)
      · exact ⟨Cp t, Polynomial.C_injective (e.injective (ht.trans h.symm))⟩
      obtain ⟨q, hq⟩ := Polynomial.X_dvd_sub_C (p := e (Cp a))
      change e (Cp a) - Cp (f a) = Xp * q at hq
      have hq0 : q ≠ 0 := by
        intro hz
        rw [hz, mul_zero, sub_eq_zero] at hq
        exact h hq
      have hdeg := congrArg Polynomial.natDegree hq
      rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hq0, Polynomial.natDegree_X] at hdeg
      have hle : (e (Cp a) - Cp (f a)).natDegree ≤ d := by
        simpa [hd] using Polynomial.natDegree_sub_le (e (Cp a)) (Cp (f a))
      let b := a - H (Cp t)
      have hb : e (Cp b) = Xp * q := by
        change e (Cp (a - H (Cp t))) = Xp * q
        rw [map_sub, map_sub, ht, hq]
      have hb0 : b ≠ 0 := by
        intro hz
        rw [hz, map_zero, map_zero] at hb
        exact (mul_ne_zero Polynomial.X_ne_zero hq0) hb.symm
      have hdiv : e.symm q ∣ Cp b := by
        refine ⟨Cp u, e.injective ?_⟩
        rw [hb, map_mul, e.apply_symm_apply, hu, mul_comm q]
      have hc := hp_factor_of_constant hb0 hdiv
      have hq' : e (Cp ((e.symm q).coeff 0)) = q := by rw [← hc, e.apply_symm_apply]
      obtain ⟨p, hp⟩ := ih q.natDegree (by omega) ((e.symm q).coeff 0)
        (congrArg Polynomial.natDegree hq')
      refine ⟨Xp * p + Cp t, Polynomial.C_injective (e.injective ?_)⟩
      simp only [map_add, map_mul, HX, hp, hu, hq', ht]
      linear_combination -hq
  let EA : Polynomial T ≃ₐ[ℂ] A :=
    AlgEquiv.ofBijective H ⟨injH, fun a => surH _ a rfl⟩
  let v := qc_cc B (e Xp)
  let V : Polynomial T →ₐ[ℂ] B :=
    Polynomial.eval₂AlgHom T.val v (fun _ => Commute.all _ _)
  let W : Polynomial A →ₐ[ℂ] Polynomial T :=
    Polynomial.eval₂AlgHom (Polynomial.CAlgHom.comp f') Xp (fun _ => Commute.all _ _)
  have VC (t : T) : V (Cp t) = (t : B) := by simp [V, Polynomial.eval₂AlgHom_apply]
  have VX : V Xp = v := by simp [V, Polynomial.eval₂AlgHom_apply]
  have WC (a : A) : W (Cp a) = Cp (f' a) := by simp [W, Polynomial.eval₂AlgHom_apply]
  have WX : W Xp = Xp := by simp [W, Polynomial.eval₂AlgHom_apply]
  have VW : V.comp W = (qc_cc B).comp e.toAlgHom := by
    apply Polynomial.algHom_ext'
    · apply AlgHom.ext
      intro a
      exact (congrArg V (WC a)).trans (VC (f' a))
    · exact (congrArg V WX).trans VX
  let K : B →ₐ[ℂ] Polynomial T := (W.comp e.symm.toAlgHom).comp Polynomial.CAlgHom
  have hz : (W.comp e.symm.toAlgHom) Xp = 0 := by
    change W (e.symm Xp) = 0
    rw [← hu, e.symm_apply_apply, WC]
    have hfu : f' u = 0 := by
      apply Subtype.ext
      change qc_cc B (e (Cp u)) = 0
      rw [hu]
      exact Polynomial.coeff_X_zero
    rw [hfu, map_zero]
  have hK (p : Polynomial B) : K (qc_cc B p) = W (e.symm p) :=
    qc_drop (W.comp e.symm.toAlgHom) hz p
  have VK : V.comp K = AlgHom.id ℂ B := by
    apply AlgHom.ext
    intro b
    have h := DFunLike.congr_fun VW (e.symm (Cp b))
    change V (K b) = qc_cc B (e (e.symm (Cp b))) at h
    rw [e.apply_symm_apply] at h
    exact h.trans Polynomial.coeff_C_zero
  have KV : K.comp V = AlgHom.id ℂ (Polynomial T) := by
    apply Polynomial.algHom_ext'
    · apply AlgHom.ext
      intro t
      change K (V (Cp t)) = Cp t
      rw [VC]
      change W (e.symm (Cp (t : B))) = Cp t
      rw [← liftC t, e.symm_apply_apply, WC]
      apply congrArg (fun z : T => Cp z)
      apply Subtype.ext
      change qc_cc B (e (Cp (g (t : B)))) = (t : B)
      rw [liftC]
      exact Polynomial.coeff_C_zero
    · change K (V Xp) = Xp
      rw [VX]
      change K (qc_cc B (e Xp)) = Xp
      rw [hK, e.symm_apply_apply, WX]
  exact ⟨EA.symm.trans (AlgEquiv.ofAlgHom V K VK KV)⟩

end
```
