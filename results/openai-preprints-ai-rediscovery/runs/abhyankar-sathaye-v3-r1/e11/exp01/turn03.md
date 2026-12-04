```lean
open scoped Polynomial

theorem quad_difference_divides_axis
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

theorem quad_reflection_odd_is_base_divisor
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
  have hdiv := quad_difference_divides_axis σ x y (Polynomial.C z) T (B O)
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
```
