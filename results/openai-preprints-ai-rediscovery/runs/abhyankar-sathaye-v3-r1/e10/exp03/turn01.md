```lean
-- V and W represent divisor classes over ℚ on the surface and its affine open.
-- The localization hypothesis says that boundary classes span the kernel.
theorem four_skew_lines_restriction
    {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    (res : V →ₗ[ℚ] W) (boundary : (Fin 3 → ℚ) →ₗ[ℚ] V)
    (hloc : LinearMap.ker res ≤ LinearMap.range boundary)
    (inter : V →ₗ[ℚ] (Fin 4 → ℚ)) (L : Fin 4 → V)
    (hskew : ∀ i j, inter (L i) j = if i = j then -1 else 0) :
    ∃ i, res (L i) ≠ 0 := by
  classical
  by_contra! h
  have lift (i : Fin 4) : ∃ v, boundary v = L i :=
    hloc (show L i ∈ LinearMap.ker res from h i)
  choose v hv using lift
  have hs : Function.Surjective (inter.comp boundary) := by
    intro t
    refine ⟨∑ i, (-t i) • v i, ?_⟩
    change inter (boundary (∑ i, (-t i) • v i)) = t
    funext j
    simp only [map_sum, map_smul, hv, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hskew]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [hij]
    · simp
  have hd : Module.finrank ℚ (Fin 4 → ℚ) ≤ Module.finrank ℚ (Fin 3 → ℚ) :=
    LinearMap.finrank_le_finrank_of_surjective (inter.comp boundary) hs
  have h43 : 4 ≤ 3 := by simpa using hd
  omega

theorem cubic_boundary_class_obstruction
    (F : MvPolynomial (Fin 3) ℂ)
    {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    (res : V →ₗ[ℚ] W) (boundary : (Fin 3 → ℚ) →ₗ[ℚ] V)
    (hloc : LinearMap.ker res ≤ LinearMap.range boundary)
    (inter : V →ₗ[ℚ] (Fin 4 → ℚ)) (L : Fin 4 → V)
    (hskew : ∀ i j, inter (L i) j = if i = j then -1 else 0)
    (hfactorial : QuotientIsPolynomialRing 3 F → Subsingleton W) :
    ¬ QuotientIsPolynomialRing 3 F := by
  intro hF
  letI : Subsingleton W := hfactorial hF
  obtain ⟨i, hi⟩ := four_skew_lines_restriction res boundary hloc inter L hskew
  exact hi (Subsingleton.elim _ _)

-- Two rulings of explicit lines on the Fermat cubic, in homogeneous coordinates.
private noncomputable def fermatLineA (a s t : ℂ) : Fin 4 → ℂ :=
  ![-a*s, s, -a*t, t]

private noncomputable def fermatLineB (w s t : ℂ) : Fin 4 → ℂ :=
  ![-s, -w*t, s, t]

private def fermatCubicValue (x : Fin 4 → ℂ) : ℂ :=
  x 0 ^ 3 + x 1 ^ 3 + x 2 ^ 3 + x 3 ^ 3

theorem fermat_lines_lie_on_cubic (a s t : ℂ) (ha : a^3 = 1) :
    fermatCubicValue (fermatLineA a s t) = 0 ∧
    fermatCubicValue (fermatLineB a s t) = 0 := by
  change (-a*s)^3 + s^3 + (-a*t)^3 + t^3 = 0 ∧
    (-s)^3 + (-a*t)^3 + s^3 + t^3 = 0
  constructor <;> simp [mul_pow, ha] <;> ring

theorem fermat_distinct_A_skew {a b s t u v : ℂ} (hab : a ≠ b)
    (he : fermatLineA a s t = fermatLineA b u v) : s = 0 ∧ t = 0 := by
  have h₀ : -a*s = -b*u := congrFun he 0
  have h₁ : s = u := congrFun he 1
  have h₂ : -a*t = -b*v := congrFun he 2
  have h₃ : t = v := congrFun he 3
  subst u
  subst v
  have hs : (a-b)*s = 0 := by linear_combination -h₀
  have ht : (a-b)*t = 0 := by linear_combination -h₂
  exact ⟨(mul_eq_zero.mp hs).resolve_left (sub_ne_zero.mpr hab),
    (mul_eq_zero.mp ht).resolve_left (sub_ne_zero.mpr hab)⟩

theorem fermat_A_B_skew {a w s t u v : ℂ} (ha : a ≠ 0) (hw : w ≠ 1)
    (he : fermatLineA a s t = fermatLineB w u v) : s = 0 ∧ t = 0 := by
  have h₀ : -a*s = -u := congrFun he 0
  have h₁ : s = -w*v := congrFun he 1
  have h₂ : -a*t = u := congrFun he 2
  have h₃ : t = v := congrFun he 3
  subst v
  have h : (a*(w-1))*t = 0 := by linear_combination h₀ + a*h₁ + h₂
  have ht := (mul_eq_zero.mp h).resolve_left (mul_ne_zero ha (sub_ne_zero.mpr hw))
  exact ⟨by simpa [ht] using h₁, ht⟩
```
