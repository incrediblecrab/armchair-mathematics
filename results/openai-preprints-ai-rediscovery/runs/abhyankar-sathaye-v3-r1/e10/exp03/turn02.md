```lean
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
    LinearMap.finrank_le_finrank_of_surjective hs
  simpa using hd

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
  constructor
  · linear_combination -(s^3 + t^3) * ha
  · linear_combination -(t^3) * ha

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

open MvPolynomial

theorem split_quadric_coordinate (a b c e : ℂ) (hc : c ≠ 0) :
    IsCoordinate 3
      (X 0 * X 1 + C a * X 0 + C b * X 1 + C c * X 2 + C e) := by
  let R := MvPolynomial (Fin 3) ℂ
  let x : R := X 0
  let y : R := X 1
  let z : R := X 2
  let T := x * y + C a * x + C b * y + C e
  let S (v : R) : R →ₐ[ℂ] R := aeval ![x, y, v]
  have sx (v : R) : S v x = x := aeval_X _ _
  have sy (v : R) : S v y = y := aeval_X _ _
  have sz (v : R) : S v z = v := aeval_X _ _
  have sc (v : R) (k : ℂ) : S v (C k) = C k := (S v).commutes k
  have st (v : R) : S v T = T := by
    simp only [T, map_add, map_mul, sx, sy, sc]
  let f := S (C c * z + T)
  let g := S (C c⁻¹ * (z - T))
  have hl : (C c⁻¹ : R) * C c = 1 := by rw [← map_mul, inv_mul_cancel₀ hc, map_one]
  have hr : (C c : R) * C c⁻¹ = 1 := by rw [mul_comm, hl]
  have fg : f.comp g = AlgHom.id ℂ R := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · change f (g x) = x
      simp only [f, g, sx]
    · change f (g y) = y
      simp only [f, g, sy]
    · change f (g z) = z
      simp only [f, g, sz, map_mul, sc, map_sub, st, add_sub_cancel_right,
        ← mul_assoc, hl, one_mul]
  have gf : g.comp f = AlgHom.id ℂ R := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · change g (f x) = x
      simp only [f, g, sx]
    · change g (f y) = y
      simp only [f, g, sy]
    · change g (f z) = z
      simp only [f, g, sz, map_add, map_mul, sc, st, ← mul_assoc, hr, one_mul,
        sub_add_cancel]
  refine ⟨AlgEquiv.ofAlgHom f g fg gf, 2, ?_⟩
  change f z = _
  rw [show f z = C c * z + T from sz _]
  dsimp only [T, x, y, z]
  ring

private noncomputable def splitQuadricHom (a b c e : ℂ) : MvPolynomial (Fin 4) ℂ :=
  X 0 * X 1 + C a * X 0 * X 3 + C b * X 1 * X 3 + C c * X 2 * X 3 + C e * X 3 ^ 2

theorem split_quadric_coordinate_of_regular_at_infinity (a b c e : ℂ)
    (hreg : ∃ i : Fin 4, eval (![0,0,1,0] : Fin 4 → ℂ)
      (pderiv i (splitQuadricHom a b c e)) ≠ 0) :
    IsCoordinate 3
      (X 0 * X 1 + C a * X 0 + C b * X 1 + C c * X 2 + C e) := by
  apply split_quadric_coordinate
  intro hz
  subst c
  obtain ⟨i, hi⟩ := hreg
  apply hi
  fin_cases i <;>
    simp [splitQuadricHom, pow_two, Derivation.leibniz, smul_eq_mul, MvPolynomial.pderiv_X]
```
