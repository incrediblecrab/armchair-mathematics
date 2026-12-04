```lean
open scoped Polynomial

theorem quad_even_odd_split {R : Type*} [CommRing R] (y : R[X]) :
    ∃ E O : R[X], y = Polynomial.aeval (Polynomial.X^2 : R[X]) E +
      Polynomial.X * Polynomial.aeval (Polynomial.X^2 : R[X]) O := by
  let B : R[X] →ₐ[R] R[X] := Polynomial.aeval (Polynomial.X^2 : R[X])
  have hC (a : R) : B (Polynomial.C a) = Polynomial.C a := B.commutes a
  have hX : B Polynomial.X = Polynomial.X^2 := Polynomial.aeval_X _
  change ∃ E O, y = B E + Polynomial.X * B O
  refine Polynomial.recOnHorner (M := fun p => ∃ E O, p = B E + Polynomial.X * B O)
    y ?_ ?_ ?_
  · exact ⟨0, 0, by simp⟩
  · rintro p a _ _ ⟨E, O, h⟩
    refine ⟨E + Polynomial.C a, O, ?_⟩
    rw [h, map_add, hC]
    ring
  · rintro p _ ⟨E, O, h⟩
    refine ⟨Polynomial.X * O, E, ?_⟩
    rw [h, map_mul, hX]
    ring

theorem quad_square_on_axis (p : ℂ[X]) (c : ℂ)
    (h : p^2 = Polynomial.X^2 + Polynomial.C c) :
    (p = Polynomial.X ∨ p = -Polynomial.X) ∧ c = 0 := by
  have hp : (p - Polynomial.X) * (p + Polynomial.X) = Polynomial.C c := by
    linear_combination h
  by_cases hc : c = 0
  · rw [hc, map_zero] at hp
    refine ⟨(mul_eq_zero.mp hp).imp sub_eq_zero.mp (fun he => ?_), hc⟩
    linear_combination he
  have hu : IsUnit ((p - Polynomial.X) * (p + Polynomial.X)) := by
    rw [hp]
    exact (isUnit_iff_ne_zero.mpr hc).map Polynomial.C
  obtain ⟨a, _, ha⟩ := Polynomial.isUnit_iff.mp (isUnit_of_mul_isUnit_left hu)
  obtain ⟨b, _, hb⟩ := Polynomial.isUnit_iff.mp (isUnit_of_mul_isUnit_right hu)
  have he : Polynomial.C b - Polynomial.C a = (Polynomial.X + Polynomial.X : ℂ[X]) := by
    rw [ha, hb]
    ring
  have hh := congrArg (fun q : ℂ[X] => q.coeff 1) he
  norm_num at hh

theorem quad_parity_linear (E : ℂ[X]) (c e : ℂ)
    (h : E.comp (Polynomial.X^2) + Polynomial.X * Polynomial.C c =
      Polynomial.X * Polynomial.C e) :
    c = e ∧ E.comp (Polynomial.X^2) = 0 := by
  have hf : (Polynomial.X^2 : ℂ[X]).comp (-Polynomial.X) = Polynomial.X^2 := by
    rw [Polynomial.pow_comp, Polynomial.X_comp]
    ring
  have hr := congrArg (fun p : ℂ[X] => p.comp (-Polynomial.X)) h
  simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.comp_assoc, hf,
    Polynomial.X_comp, Polynomial.C_comp] at hr
  have hzero : (2 : ℂ[X]) * E.comp (Polynomial.X^2) = 0 := by
    linear_combination h + hr
  have hE := (mul_eq_zero.mp hzero).resolve_left (by norm_num)
  rw [hE, zero_add] at h
  exact ⟨Polynomial.C_injective (mul_left_cancel₀ Polynomial.X_ne_zero h), hE⟩

theorem quad_axis_divisor_constant {c : ℂ[X]} (hd : c ∣ Polynomial.X)
    (hc : c.eval 0 ≠ 0) : c = Polynomial.C (c.eval 0) := by
  obtain ⟨b, hb⟩ := hd
  have cn : c ≠ 0 := fun h => hc (by simp [h])
  have bn : b ≠ 0 := fun h => Polynomial.X_ne_zero (by rw [hb, h, mul_zero])
  have he := congrArg (Polynomial.eval (0 : ℂ)) hb
  have hb0 : b.eval 0 = 0 :=
    (mul_eq_zero.mp (by simpa using he.symm)).resolve_left hc
  have hdg := congrArg Polynomial.natDegree hb
  rw [Polynomial.natDegree_X, Polynomial.natDegree_mul cn bn] at hdg
  have hpos : b.natDegree ≠ 0 := by
    intro h
    obtain ⟨a, ha⟩ : ∃ a : ℂ, b = Polynomial.C a :=
      ⟨_, Polynomial.eq_C_of_natDegree_eq_zero h⟩
    rw [ha, Polynomial.eval_C] at hb0
    exact bn (by rw [ha, hb0, map_zero])
  obtain ⟨a, ha⟩ : ∃ a : ℂ, c = Polynomial.C a :=
    ⟨_, Polynomial.eq_C_of_natDegree_eq_zero (by omega)⟩
  rw [ha, Polynomial.eval_C]

theorem quad_even_axis_lift (E : (ℂ[X])[X])
    (h : (E.map (Polynomial.evalRingHom (0 : ℂ))).comp (Polynomial.X^2) = 0) :
    ∃ H : (ℂ[X])[X], E = Polynomial.C Polynomial.X * H := by
  let g := E.map (Polynomial.evalRingHom (0 : ℂ))
  change g.comp (Polynomial.X^2) = 0 at h
  have hd := congrArg Polynomial.natDegree h
  rw [Polynomial.natDegree_comp, Polynomial.natDegree_pow, Polynomial.natDegree_X,
    Polynomial.natDegree_zero] at hd
  obtain ⟨a, ha⟩ : ∃ a : ℂ, g = Polynomial.C a :=
    ⟨_, Polynomial.eq_C_of_natDegree_eq_zero (by omega)⟩
  rw [ha, Polynomial.C_comp] at h
  have hg : g = 0 := ha.trans h
  apply Polynomial.C_dvd_iff_dvd_coeff.mpr
  intro i
  have he := congrArg (fun p : ℂ[X] => p.coeff i) hg
  have he' : (E.coeff i).eval 0 = 0 := by
    simpa only [g, Polynomial.coeff_map, Polynomial.coeff_zero] using he
  have hdvd : Polynomial.X - Polynomial.C 0 ∣ E.coeff i :=
    Polynomial.dvd_iff_isRoot.mpr he'
  simpa using hdvd
```
