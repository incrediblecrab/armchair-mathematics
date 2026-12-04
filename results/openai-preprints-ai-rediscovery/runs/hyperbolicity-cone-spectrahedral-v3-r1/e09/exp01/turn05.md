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
    simp [Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.one_apply, d, ite_mul]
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
  simpa only [hd] using fibre_trace_saturation B hp d y y (hd y) hy htr a

theorem fibre_psd_entry_cauchy {m : Type*} [Fintype m] (A : Matrix m m ℝ)
    (hA : A.PosSemidef) (i j : m) : A i j ^ 2 ≤ A i i * A j j := by
  classical
  have hs : A j i = A i j := congrFun (congrFun hA.isHermitian i) j
  have test (u v : ℝ) : 0 ≤ A i i*u^2 + 2*A i j*(u*v) + A j j*v^2 := by
    let w := fun k : m => (if k = i then u else 0) + (if k = j then v else 0)
    have hh := hA.dotProduct_mulVec_nonneg w
    rw [← glueQ_eq] at hh
    simp [glueQ, w, add_mul, mul_add, ite_mul, mul_ite, Finset.sum_add_distrib] at hh
    rw [hs] at hh
    nlinarith only [hh]
  generalize hp' : A i i = p at *
  generalize hq' : A i j = q at *
  generalize hr' : A j j = r at *
  have hp : 0 ≤ p := by simpa using test 1 0
  rcases hp.eq_or_lt with he | hp
  · subst p
    by_cases hq : q = 0
    · simp [hq]
    · have hbad := test (-(r+1)/(2*q)) 1
      have hc : 2*q * (-(r+1)/(2*q)) = -(r+1) := by field_simp [hq]
      simp only [zero_mul, zero_add, mul_one, one_pow, hc] at hbad
      linarith
  · have hh : 0 ≤ p*(p*r-q^2) := calc
      0 ≤ _ := test q (-p)
      _ = _ := by ring
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hh hp)

#find _ ↔ ∃ B : Matrix _ _ _, _ = B.conjTranspose * B
#find _ ↔ ∃ B : Matrix _ _ _, _ = B.transpose * B
#check Matrix.IsHermitian.spectral_theorem
#check Matrix.PosSemidef.eigenvalues_nonneg
```
