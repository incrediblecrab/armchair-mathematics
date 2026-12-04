```lean
private theorem fibre_null_cross {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hp : ∀ v, 0 ≤ B v v)
    (u v : E) (hu : B u u = 0) : B u v + B v u = 0 := by
  by_contra hn
  let t := -(B v v + 1) / (B u v + B v u)
  have ht : t * (B u v + B v u) = -(B v v + 1) := div_mul_cancel₀ _ hn
  have hh := hp (t • u + v)
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, hu, mul_zero, zero_add] at hh
  nlinarith only [hh, ht]

theorem fibre_trace_saturation {E J : Type*} [AddCommGroup E] [Module ℝ E] [Fintype J]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hp : ∀ v, 0 ≤ B v v)
    (F : J → E) (c : J → ℝ) (y : E)
    (hy : ∑ i, c i • F i = y) (hc : ∑ i, c i ^ 2 = 1)
    (htr : ∑ i, B (F i) (F i) = B y y) (z : J → ℝ) :
    B (∑ i, z i • F i) (∑ i, z i • F i) = B y y * (∑ i, z i * c i)^2 := by
  classical
  have hL (v : E) (d : J → ℝ) :
      B (∑ i, d i • F i) v = ∑ i, d i * B (F i) v := by
    simp [map_sum, LinearMap.sum_apply]
  have hR (v : E) (d : J → ℝ) :
      B v (∑ i, d i • F i) = ∑ i, d i * B v (F i) := by
    simp [map_sum]
  let R (i : J) := F i - c i • y
  have hterm (i : J) : B (R i) (R i) =
      B (F i) (F i) - c i * B (F i) y - c i * B y (F i) + c i^2 * B y y := by
    simp only [R, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    ring
  have hzero : ∑ i, B (R i) (R i) = 0 := by
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← hL y c, ← hR y c, hy, htr, ← Finset.sum_mul, hc]
    ring
  have hnull (i : J) : B (R i) (R i) = 0 := by
    have hle := Finset.single_le_sum (fun j (_ : j ∈ (Finset.univ : Finset J)) => hp (R j))
      (Finset.mem_univ i)
    exact le_antisymm (hzero ▸ hle) (hp _)
  have hcross (i : J) (v : E) :
      B (F i) v + B v (F i) = c i * (B y v + B v y) := by
    have hh := fibre_null_cross B hp (R i) v (hnull i)
    simp only [R, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      smul_eq_mul] at hh
    linear_combination hh
  let a := ∑ i, z i • F i
  have hmix (v : E) :
      B a v + B v a = (∑ i, z i * c i) * (B y v + B v y) := by
    dsimp only [a]
    rw [hL, hR, ← Finset.sum_add_distrib, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [← mul_add, hcross i v, mul_assoc]
  change B a a = _
  linear_combination (hmix a + (∑ i, z i * c i) * hmix y) / 2

noncomputable def fibreEntryB {n m : Type*}
    (T : Matrix n n ℝ →ₗ[ℝ] Matrix m m ℝ) (i j : m) :
    (n → ℝ) →ₗ[ℝ] (n → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun a b => T (Matrix.vecMulVec a b) i j)
    (by intro a b c; simp [Matrix.add_vecMulVec])
    (by intro r a b; simp [Matrix.smul_vecMulVec])
    (by intro a b c; simp [Matrix.vecMulVec_add])
    (by intro r a b; simp [Matrix.vecMulVec_smul])

theorem fibre_outer_psd {n : Type*} [Fintype n] (a : n → ℝ) :
    (Matrix.vecMulVec a a).PosSemidef := by
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  constructor
  · ext i j
    change a j * a i = a i * a j
    ring
  · intro v
    rw [← glueQ_eq]
    have he : glueQ (Matrix.vecMulVec a a) v = (∑ i, v i * a i)^2 := by
      simp only [glueQ, Matrix.vecMulVec_apply, pow_two, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [he]
    exact sq_nonneg _

theorem fibre_diagonal_entry {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (T : Matrix n n ℝ →ₗ[ℝ] Matrix m m ℝ)
    (hT : ∀ M, M.PosSemidef → (T M).PosSemidef)
    (i : m) (y : n → ℝ) (hy : ∑ k, y k ^ 2 = 1)
    (hker : T (1 - Matrix.vecMulVec y y) i i = 0) (a : n → ℝ) :
    T (Matrix.vecMulVec a a) i i = T 1 i i * (∑ k, a k * y k)^2 := by
  classical
  let d (k j : n) : ℝ := if k = j then 1 else 0
  have hd (z : n → ℝ) : ∑ k, z k • d k = z := by
    funext j
    simp [d, Finset.sum_apply, Pi.smul_apply, mul_ite]
  have hid : ∑ k, Matrix.vecMulVec (d k) (d k) = (1 : Matrix n n ℝ) := by
    ext k j
    simp [Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.one_apply, d, eq_comm]
  have h1 : T 1 i i = T (Matrix.vecMulVec y y) i i := by
    apply sub_eq_zero.mp
    simpa [map_sub] using hker
  let B := fibreEntryB T i i
  have hp (v : n → ℝ) : 0 ≤ B v v :=
    (hT _ (fibre_outer_psd v)).diag_nonneg
  have htr : ∑ k, B (d k) (d k) = B y y := by
    change ∑ k, T (Matrix.vecMulVec (d k) (d k)) i i = T (Matrix.vecMulVec y y) i i
    rw [← h1]
    simpa only [map_sum, Matrix.sum_apply] using congrArg (fun M => T M i i) hid
  rw [h1]
  change B a a = B y y * (∑ k, a k * y k)^2
  simpa only [hd] using fibre_trace_saturation B hp d y y (hd y) hy htr a

private theorem fibre_scalar_cauchy {p q r : ℝ}
    (h : ∀ u v : ℝ, 0 ≤ p*u^2 + 2*q*(u*v) + r*v^2) : q^2 ≤ p*r := by
  have hp : 0 ≤ p := by simpa using h 1 0
  rcases hp.eq_or_lt with he | hp
  · subst p
    by_cases hq : q = 0
    · simp [hq]
    · have hbad := h (-(r+1)/(2*q)) 1
      have hc : 2*q * (-(r+1)/(2*q)) = -(r+1) := by field_simp [hq]
      simp only [zero_mul, zero_add, mul_one, one_pow] at hbad
      linarith only [hc, hbad]
  · have hh : 0 ≤ p*(p*r-q^2) := calc
      0 ≤ p*q^2 + 2*q*(q*(-p)) + r*(-p)^2 := h q (-p)
      _ = _ := by ring
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hh hp)

theorem fibre_psd_entry_cauchy {m : Type*} [Fintype m] (A : Matrix m m ℝ)
    (hA : A.PosSemidef) (i j : m) : A i j ^ 2 ≤ A i i * A j j := by
  classical
  have hs : A j i = A i j := congrFun (congrFun hA.isHermitian i) j
  apply fibre_scalar_cauchy
  intro u v
  let w := fun k : m => (if k = i then u else 0) + (if k = j then v else 0)
  have hh := hA.dotProduct_mulVec_nonneg w
  rw [← glueQ_eq] at hh
  simp [glueQ, w, add_mul, mul_add, ite_mul, mul_ite, Finset.sum_add_distrib] at hh
  rw [hs] at hh
  nlinarith only [hh]

private theorem fibre_quadratic_coeff {q₀ q₁ q₂ r s K : ℝ}
    (h : ∀ u v : ℝ, (q₀*u^2 + q₁*(u*v) + q₂*v^2)^2 ≤
      K * ((r*u+v)*(s*u+v))^2) :
    q₀ = q₂*r*s := by
  have root (z : ℝ) (hz : z = r ∨ z = s) :
      q₀ - q₁*z + q₂*z^2 = 0 := by
    have hh : (q₀ - q₁*z + q₂*z^2)^2 ≤ 0 := calc
      _ = (q₀*1^2 + q₁*(1*(-z)) + q₂*(-z)^2)^2 := by ring
      _ ≤ _ := h 1 (-z)
      _ = 0 := by rcases hz with he | he <;> subst z <;> ring
    simpa using le_antisymm hh (sq_nonneg _)
  have hr := root r (Or.inl rfl)
  by_cases he : r = s
  · subst s
    have bounded (t : ℝ) : (q₂ + (q₁-2*q₂*r)*t)^2 ≤ K := calc
      _ = (q₀*t^2 + q₁*(t*(1-r*t)) + q₂*(1-r*t)^2)^2 := by
        apply congrArg (fun z : ℝ => z^2)
        linear_combination -(t^2) * hr
      _ ≤ _ := h t (1-r*t)
      _ = K := by ring
    have hd : q₁-2*q₂*r = 0 := by
      by_contra hn
      have ht := bounded ((K+1-q₂)/(q₁-2*q₂*r))
      have hc : (q₁-2*q₂*r)*((K+1-q₂)/(q₁-2*q₂*r)) = K+1-q₂ := by
        field_simp [hn]
      rw [hc] at ht
      nlinarith only [ht, sq_nonneg (2*K+1)]
    linear_combination hr + r * hd
  · have hs := root s (Or.inr rfl)
    have hp : (r-s)*(q₁-q₂*(r+s)) = 0 := by linear_combination hs - hr
    have hd := (mul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr he)
    linear_combination hr + r * hd

private theorem fibre_mixed_form_factor {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (f g : E →ₗ[ℝ] ℝ) (K : ℝ)
    (h : ∀ a, (B a a)^2 ≤ K * (f a * g a)^2)
    (b : E) (hf : f b ≠ 0) (hg : g b ≠ 0) (a : E) :
    B a a = (B b b / (f b * g b)) * (f a * g a) := by
  let r := f a / f b
  let s := g a / g b
  have hr : r * f b = f a := div_mul_cancel₀ _ hf
  have hs : s * g b = g a := div_mul_cancel₀ _ hg
  have hscaled (u v : ℝ) :
      (B a a*u^2 + (B a b + B b a)*(u*v) + B b b*v^2)^2 ≤
        (K*(f b*g b)^2) * ((r*u+v)*(s*u+v))^2 := calc
    _ = (B (u • a + v • b) (u • a + v • b))^2 := by
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      ring
    _ ≤ _ := h _
    _ = _ := by
      simp only [map_add, map_smul, smul_eq_mul]
      rw [← hr, ← hs]
      ring
  calc
    B a a = B b b*r*s := fibre_quadratic_coeff hscaled
    _ = _ := by dsimp [r, s]; field_simp [hf, hg] <;> ring

private theorem fibre_avoid_hyperplanes {E J : Type*} [AddCommGroup E] [Module ℝ E]
    [Fintype J] (f : J → E →ₗ[ℝ] ℝ) (hne : ∀ j, ∃ c, f j c ≠ 0) :
    ∃ b, ∀ j, f j b ≠ 0 := by
  classical
  have aux (S : Finset J) : ∃ b, ∀ j ∈ S, f j b ≠ 0 := by
    induction S using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | insert i S hi ih =>
      obtain ⟨b, hb⟩ := ih
      obtain ⟨c, hc⟩ := hne i
      let r (j : J) := -(f j b) / f j c
      let t := (∑ j, |r j|) + 1
      have ht (j : J) : r j < t := by
        have hle : |r j| ≤ ∑ k, |r k| :=
          Finset.single_le_sum (fun k _ => abs_nonneg (r k)) (Finset.mem_univ j)
        dsimp only [t]
        linarith [le_abs_self (r j)]
      refine ⟨b + t • c, ?_⟩
      intro j hj hz
      simp only [map_add, map_smul, smul_eq_mul] at hz
      by_cases hjc : f j c = 0
      · rcases Finset.mem_insert.mp hj with he | hj'
        · subst j
          exact hc hjc
        · exact hb j hj' (by simpa [hjc] using hz)
      · apply (ht j).ne
        exact (div_eq_iff hjc).2 (by linarith only [hz])
  obtain ⟨b, hb⟩ := aux Finset.univ
  exact ⟨b, fun j => hb j (Finset.mem_univ j)⟩

noncomputable def fibreDotL {n : Type*} [Fintype n] (y : n → ℝ) :
    (n → ℝ) →ₗ[ℝ] ℝ where
  toFun a := ∑ k, a k * y k
  map_add' a b := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' t a := by simp [Finset.mul_sum, mul_assoc]

theorem fibre_rankOne_gram_of_saturation {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m]
    (T : Matrix n n ℝ →ₗ[ℝ] Matrix m m ℝ)
    (hT : ∀ M, M.PosSemidef → (T M).PosSemidef)
    (y : m → n → ℝ) (hy : ∀ i, ∑ k, y i k ^ 2 = 1)
    (hker : ∀ i, T (1 - Matrix.vecMulVec (y i) (y i)) i i = 0) :
    ∃ C : Matrix m m ℝ, C.PosSemidef ∧
      ∀ (a : n → ℝ) i j, T (Matrix.vecMulVec a a) i j =
        C i j * ((∑ k, a k * y i k) * ∑ l, a l * y j l) := by
  classical
  let f (i : m) := fibreDotL (y i)
  have hunit (i : m) : f i (y i) = 1 := by
    change ∑ k, y i k * y i k = 1
    simpa only [pow_two] using hy i
  obtain ⟨b, hb⟩ := fibre_avoid_hyperplanes f
    (fun i => ⟨y i, (hunit i) ▸ one_ne_zero⟩)
  let D := Matrix.diagonal (fun i => (f i b)⁻¹)
  let C := D.conjTranspose * T (Matrix.vecMulVec b b) * D
  refine ⟨C, (hT _ (fibre_outer_psd b)).conjTranspose_mul_mul_same D, ?_⟩
  intro a i j
  have hc : C i j = T (Matrix.vecMulVec b b) i j / (f i b * f j b) := by
    simp [C, D, Matrix.diagonal_mul, Matrix.mul_diagonal, div_eq_mul_inv,
      mul_comm, mul_assoc, mul_left_comm]
  have diag (v : n → ℝ) (k : m) :
      T (Matrix.vecMulVec v v) k k = T 1 k k * (f k v)^2 :=
    fibre_diagonal_entry T hT k (y k) (hy k) (hker k) v
  have bound (v : n → ℝ) : (fibreEntryB T i j v v)^2 ≤
      (T 1 i i * T 1 j j) * (f i v * f j v)^2 := calc
    _ ≤ T (Matrix.vecMulVec v v) i i * T (Matrix.vecMulVec v v) j j :=
      fibre_psd_entry_cauchy _ (hT _ (fibre_outer_psd v)) i j
    _ = _ := by rw [diag v i, diag v j]; ring
  rw [hc]
  exact fibre_mixed_form_factor (fibreEntryB T i j) (f i) (f j) _ bound b (hb i) (hb j) a
```
