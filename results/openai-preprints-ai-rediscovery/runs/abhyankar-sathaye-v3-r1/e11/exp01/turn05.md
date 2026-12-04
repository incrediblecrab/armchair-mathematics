```lean
open scoped Polynomial

private theorem quad_diff_axis
    {k A : Type*} [CommRing k] [CommRing A] [IsDomain A] [Algebra k A]
    (σ : A →ₐ[k] A) (x y z t a : A)
    (hz : σ z = z) (hd : σ (z*x + y^2) = z*x + y^2)
    (ht : t ∈ Algebra.adjoin k ({x,y,z} : Set A))
    (hm : t ≠ σ t) (ha : y - σ y = a * (t - σ t)) : a ∣ z := by
  rw [map_add, map_mul, map_pow, hz] at hd
  have hx : y - σ y ∣ z * (x - σ x) :=
    ⟨-(y + σ y), by linear_combination -hd⟩
  have hall (r : A) (hr : r ∈ Algebra.adjoin k ({x,y,z} : Set A)) :
      y - σ y ∣ z * (r - σ r) := by
    induction hr using Algebra.adjoin_induction with
    | mem r hr =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
      rcases hr with rfl | rfl | rfl
      · exact hx
      · exact ⟨z, mul_comm _ _⟩
      · simp [hz]
    | algebraMap c => simp [σ.commutes]
    | add r s _ _ ir is =>
      obtain ⟨u, hu⟩ := ir
      obtain ⟨v, hv⟩ := is
      refine ⟨u+v, ?_⟩
      rw [map_add]
      linear_combination hu + hv
    | mul r s _ _ ir is =>
      obtain ⟨u, hu⟩ := ir
      obtain ⟨v, hv⟩ := is
      refine ⟨u*s + σ r*v, ?_⟩
      rw [map_mul]
      linear_combination s * hu + σ r * hv
  obtain ⟨b, hb⟩ := hall t ht
  rw [ha] at hb
  refine ⟨b, mul_right_cancel₀ (sub_ne_zero.mpr hm) ?_⟩
  linear_combination hb

private theorem quad_odd_divisor
    {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (z f : R) (hz : z ≠ 0) (x y E O : R[X])
    (hd : Polynomial.C z * x + y^2 = Polynomial.X^2 + Polynomial.C f)
    (hy : y = Polynomial.aeval (Polynomial.X^2 : R[X]) E +
      Polynomial.X * Polynomial.aeval (Polynomial.X^2 : R[X]) O)
    (ht : Polynomial.X ∈ Algebra.adjoin R ({x,y,Polynomial.C z} : Set R[X])) :
    ∃ c : R, c ∣ z ∧
      Polynomial.aeval (Polynomial.X^2 : R[X]) O = Polynomial.C c := by
  let T : R[X] := Polynomial.X
  let σ : R[X] →ₐ[R] R[X] := Polynomial.aeval (-T)
  let B : R[X] →ₐ[R] R[X] := Polynomial.aeval (T^2)
  have hc (r : R) : σ (Polynomial.C r) = Polynomial.C r := σ.commutes r
  have hT : σ T = -T := Polynomial.aeval_X _
  have hBT : B T = T^2 := Polynomial.aeval_X _
  have hσB : σ.comp B = B := by
    apply Polynomial.algHom_ext
    change σ (B T) = B T
    rw [hBT, map_pow, hT]
    ring
  have fixB (p : R[X]) : σ (B p) = B p := DFunLike.congr_fun hσB p
  have hm : T ≠ σ T := by
    rw [hT]
    intro he
    have hh := congrArg (fun p : R[X] => p.coeff 1) he
    have h : (1 : R) = -1 := by simpa [T] using hh
    have h2 : (2 : R) = 0 := by linear_combination h
    exact (by norm_num : (2 : R) ≠ 0) h2
  have hfix : σ (Polynomial.C z * x + y^2) = Polynomial.C z * x + y^2 := by
    rw [hd]
    change σ (T^2 + Polynomial.C f) = T^2 + Polynomial.C f
    rw [map_add, map_pow, hT, hc]
    ring
  change y = B E + T * B O at hy
  have ho : y - σ y = B O * (T - σ T) := by
    rw [hy, map_add, map_mul, fixB, fixB]
    ring
  have hdiv := quad_diff_axis σ x y (Polynomial.C z) T (B O)
    (hc z) hfix ht hm ho
  have hn : (Polynomial.C z : R[X]) ≠ 0 := Polynomial.C_ne_zero.mpr hz
  have hdeg : (B O).natDegree = 0 := by
    simpa using Polynomial.natDegree_le_of_dvd hdiv hn
  obtain ⟨c, he⟩ : ∃ c : R, B O = Polynomial.C c :=
    ⟨_, Polynomial.eq_C_of_natDegree_eq_zero hdeg⟩
  rw [he] at hdiv
  obtain ⟨v, hv⟩ := hdiv
  have hh := congrArg (Polynomial.eval (0 : R)) hv
  exact ⟨c, ⟨v.eval 0, by simpa using hh⟩, he⟩

private theorem quad_parity_split {R : Type*} [CommRing R] (y : R[X]) :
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

private theorem quad_axis_square (p : ℂ[X]) (c : ℂ)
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

private theorem quad_parity_axis (E : ℂ[X]) (c e : ℂ)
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

private theorem quad_constant_divisor {c : ℂ[X]} (hd : c ∣ Polynomial.X)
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

private theorem quad_lift_even (E : (ℂ[X])[X])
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
  change Polynomial.C (Polynomial.X : ℂ[X]) ∣ E
  rw [Polynomial.C_dvd_iff_dvd_coeff]
  intro i
  have he := congrArg (fun p : ℂ[X] => p.coeff i) hg
  have he' : (E.coeff i).eval 0 = 0 := by
    simpa only [g, Polynomial.coeff_map, Polynomial.coeff_zero] using he
  have hdvd : Polynomial.X - Polynomial.C 0 ∣ E.coeff i :=
    Polynomial.dvd_iff_isRoot.mpr he'
  simpa using hdvd

theorem quad_monic_invariant_repair (x y : (ℂ[X])[X]) (f : ℂ[X])
    (hd : Polynomial.C Polynomial.X * x + y^2 = Polynomial.X^2 + Polynomial.C f)
    (ht : Polynomial.X ∈ Algebra.adjoin (ℂ[X])
      ({x,y,Polynomial.C Polynomial.X} : Set (ℂ[X])[X])) :
    ∃ (K : (ℂ[X])[X]) (e : ℂ) (g : ℂ[X]), (e = 1 ∨ e = -1) ∧
      let z : (ℂ[X])[X] := Polynomial.C Polynomial.X
      let h := K.comp (z*x + y^2)
      y - z*h = Polynomial.X * Polynomial.C (Polynomial.C e) ∧
      x + 2*y*h - z*h^2 = Polynomial.C g := by
  let z : (ℂ[X])[X] := Polynomial.C Polynomial.X
  let T : (ℂ[X])[X] := Polynomial.X
  let d := z*x + y^2
  let sp := Polynomial.evalRingHom (0 : ℂ)
  obtain ⟨E, O, hy⟩ := quad_parity_split y
  obtain ⟨c, hc, ho⟩ := quad_odd_divisor (Polynomial.X : ℂ[X]) f
    Polynomial.X_ne_zero x y E O hd hy ht
  rw [ho] at hy
  change y = E.comp (Polynomial.X^2) + Polynomial.X * Polynomial.C c at hy
  have hsp : (y.map sp)^2 = Polynomial.X^2 + Polynomial.C (f.eval 0) := by
    simpa [sp] using congrArg (Polynomial.map sp) hd
  obtain ⟨hp, hf⟩ := quad_axis_square _ _ hsp
  obtain ⟨e, he, hey⟩ : ∃ e : ℂ, (e = 1 ∨ e = -1) ∧
      y.map sp = Polynomial.X * Polynomial.C e := by
    rcases hp with hp | hp
    · exact ⟨1, Or.inl rfl, by simpa using hp⟩
    · exact ⟨-1, Or.inr rfl, by simpa using hp⟩
  have spec : (E.map sp).comp (Polynomial.X^2) + Polynomial.X * Polynomial.C (c.eval 0) =
      Polynomial.X * Polynomial.C e := by
    simpa [Polynomial.map_comp, sp] using ((congrArg (Polynomial.map sp) hy).symm.trans hey)
  obtain ⟨hce, hE⟩ := quad_parity_axis _ _ _ spec
  have hn : c.eval 0 ≠ 0 := by rcases he with rfl | rfl <;> rw [hce] <;> norm_num
  have cc := (quad_constant_divisor hc hn).trans (congrArg Polynomial.C hce)
  obtain ⟨H, hH⟩ := quad_lift_even E hE
  obtain ⟨g, hg⟩ : (Polynomial.X : ℂ[X]) ∣ f := by
    simpa using (Polynomial.dvd_iff_isRoot.mpr hf : Polynomial.X - Polynomial.C 0 ∣ f)
  let K := H.comp (T - Polynomial.C f)
  have hk : K.comp d = H.comp (T^2) := by
    change (H.comp (Polynomial.X - Polynomial.C f)).comp (Polynomial.C Polynomial.X*x+y^2) = _
    rw [Polynomial.comp_assoc, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp,
      hd, add_sub_cancel_right]
  have repair : y - z*K.comp d = T * Polynomial.C (Polynomial.C e) := by
    rw [hk, hy, hH, Polynomial.mul_comp, Polynomial.C_comp, cc]
    dsimp only [T,z]
    ring
  have hsq : (T * Polynomial.C (Polynomial.C e))^2 = T^2 := by
    rcases he with rfl | rfl <;> simp
  have hd' : d = T^2 + z * Polynomial.C g := hd.trans (by rw [hg, map_mul])
  have hz : z ≠ 0 := Polynomial.C_ne_zero.mpr Polynomial.X_ne_zero
  refine ⟨K, e, g, he, repair, mul_left_cancel₀ hz ?_⟩
  change z * (x + 2*y*K.comp d - z*(K.comp d)^2) = z * Polynomial.C g
  calc
    _ = d - (y - z*K.comp d)^2 := by dsimp only [d]; ring
    _ = _ := by rw [repair, hsq, hd']; ring
```
