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

theorem fibre_q_outer {n : Type*} [Fintype n] (y a : n → ℝ) :
    glueQ (Matrix.vecMulVec y y) a = (∑ i, a i*y i)^2 := by
  simp only [glueQ, Matrix.vecMulVec_apply, pow_two, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem fibre_outer_psd {n : Type*} [Fintype n] (a : n → ℝ) :
    (Matrix.vecMulVec a a).PosSemidef := by
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  constructor
  · ext i j
    change a j * a i = a i * a j
    ring
  · intro v
    rw [← glueQ_eq, fibre_q_outer]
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

theorem fibre_rankOne_ext {n E : Type*} [Fintype n] [AddCommGroup E] [Module ℝ E]
    (T S : Matrix n n ℝ →ₗ[ℝ] E)
    (h : ∀ a : n → ℝ, T (Matrix.vecMulVec a a) = S (Matrix.vecMulVec a a))
    (Y : Matrix n n ℝ) (hY : Y.IsSymm) : T Y = S Y := by
  classical
  have mix (u v : n → ℝ) :
      T (Matrix.vecMulVec u v + Matrix.vecMulVec v u) =
      S (Matrix.vecMulVec u v + Matrix.vecMulVec v u) := by
    have he : Matrix.vecMulVec u v + Matrix.vecMulVec v u =
        Matrix.vecMulVec (u + v) (u + v) - Matrix.vecMulVec u u - Matrix.vecMulVec v v := by
      rw [Matrix.add_vecMulVec, Matrix.vecMulVec_add, Matrix.vecMulVec_add]
      abel
    simp only [he, map_sub, h]
  let d (k l : n) : ℝ := if k = l then 1 else 0
  have he : Y + Y = ∑ k, (Matrix.vecMulVec (d k) (Y k) + Matrix.vecMulVec (Y k) (d k)) := by
    ext i j
    have hij : Y j i = Y i j := congrFun (congrFun hY i) j
    simp [Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.add_apply, d,
      ite_mul, mul_ite, Finset.sum_add_distrib, hij]
  have hh : T (Y + Y) = S (Y + Y) := by
    simp only [he, map_sum, mix]
  simp only [map_add] at hh
  have hh' := congrArg (fun z : E => (2 : ℝ)⁻¹ • z) hh
  simpa only [← two_smul ℝ, smul_smul,
    inv_mul_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0), one_smul] using hh'

noncomputable def fibrePair {n : Type*} [Fintype n] (u v : n → ℝ) :
    Matrix n n ℝ →ₗ[ℝ] ℝ where
  toFun Y := ∑ k, ∑ l, u k * Y k l * v l
  map_add' A B := by
    change (∑ k, ∑ l, u k * (A k l + B k l) * v l) =
      (∑ k, ∑ l, u k * A k l * v l) + ∑ k, ∑ l, u k * B k l * v l
    simp only [mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' t A := by
    change (∑ k, ∑ l, u k * (t * A k l) * v l) =
      t * ∑ k, ∑ l, u k * A k l * v l
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring

theorem fibrePair_rankOne {n : Type*} [Fintype n] (u v a : n → ℝ) :
    fibrePair u v (Matrix.vecMulVec a a) = (∑ k, a k * u k) * ∑ l, a l * v l := by
  change (∑ k, ∑ l, u k * (a k * a l) * v l) = _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  ring

open scoped MatrixOrder Matrix.Norms.L2Operator in
theorem fibre_real_gram {m : Type*} [Fintype m] [DecidableEq m]
    (C : Matrix m m ℝ) (hC : C.PosSemidef) :
    ∃ U : Matrix m m ℝ, ∀ i j, C i j = ∑ r, U r i * U r j := by
  let U := CFC.sqrt C
  have hself : star U = U := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg C)).star_eq
  have he : U.conjTranspose * U = C := by
    rw [← Matrix.star_eq_conjTranspose, hself]
    exact CFC.sqrt_mul_sqrt_self C hC.nonneg
  refine ⟨U, fun i j => ?_⟩
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun he.symm i) j

theorem fibre_tensor_entries_of_rankOne {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (T : Matrix n n ℝ →ₗ[ℝ] Matrix m m ℝ) (y : m → n → ℝ)
    (C : Matrix m m ℝ) (hC : C.PosSemidef)
    (hrank : ∀ (a : n → ℝ) i j, T (Matrix.vecMulVec a a) i j =
      C i j * ((∑ k, a k * y i k) * ∑ l, a l * y j l)) :
    ∃ U : Matrix m m ℝ, ∀ Y : Matrix n n ℝ, Y.IsSymm → ∀ i j,
      T Y i j = (∑ r, U r i * U r j) * fibrePair (y i) (y j) Y := by
  obtain ⟨U, hU⟩ := fibre_real_gram C hC
  refine ⟨U, ?_⟩
  intro Y hY i j
  let L : Matrix n n ℝ →ₗ[ℝ] ℝ := {
    toFun := fun M => T M i j
    map_add' := by intro A B; simp
    map_smul' := by intro t A; simp }
  let R := C i j • fibrePair (y i) (y j)
  have he (a : n → ℝ) : L (Matrix.vecMulVec a a) = R (Matrix.vecMulVec a a) := by
    change T (Matrix.vecMulVec a a) i j = C i j * fibrePair (y i) (y j) (Matrix.vecMulVec a a)
    rw [fibrePair_rankOne, hrank]
  have hall := fibre_rankOne_ext L R he Y hY
  change T Y i j = C i j * fibrePair (y i) (y j) Y at hall
  rwa [← hU i j]

open scoped Kronecker

noncomputable def fibrePull {d m : Type*} [Fintype d] (L : Matrix d m ℝ) :
    Matrix d d ℝ →ₗ[ℝ] Matrix m m ℝ where
  toFun A := L.conjTranspose * A * L
  map_add' A B := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' t A := by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

theorem fibrePull_entry {d m : Type*} [Fintype d] (L : Matrix d m ℝ)
    (A : Matrix d d ℝ) (i j : m) :
    fibrePull L A i j = ∑ k, ∑ l, L k i * A k l * L l j := by
  change (L.conjTranspose * A * L) i j = _
  rw [Matrix.mul_assoc]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, Finset.mul_sum, mul_assoc]

theorem fibrePull_q {d m : Type*} [Fintype d] [Fintype m]
    (L : Matrix d m ℝ) (A : Matrix d d ℝ) (z : m → ℝ) :
    glueQ (fibrePull L A) z = glueQ A (L.mulVec z) := by
  let R : Matrix m Unit ℝ := fun i _ => z i
  have hc : fibrePull R (fibrePull L A) = fibrePull (L * R) A := by
    simp [fibrePull, Matrix.mul_assoc]
  calc
    glueQ (fibrePull L A) z = fibrePull R (fibrePull L A) () () :=
      (fibrePull_entry R (fibrePull L A) () ()).symm
    _ = fibrePull (L * R) A () () := by rw [hc]
    _ = _ := fibrePull_entry (L * R) A () ()

theorem fibrePull_fibre_zero {d m : Type*} [Fintype d] (L : Matrix d m ℝ)
    (A : Matrix d d ℝ) (i : m) (hk : A.mulVec (fun k => L k i) = 0) :
    fibrePull L A i i = 0 := by
  rw [fibrePull_entry]
  have h (k : d) : ∑ l, A k l * L l i = 0 := congrFun hk k
  simp only [mul_assoc, ← Finset.mul_sum, h, mul_zero, Finset.sum_const_zero]

def fibreFamilyEntries {n m : Type} [Fintype n] [DecidableEq n] [Fintype m]
    (T : Matrix n n ℝ →ₗ[ℝ] Matrix m m ℝ) : Prop :=
  ∀ (b : Type) [Fintype b] (L : Matrix m b ℝ) (y : b → n → ℝ),
    (∀ i, ∑ k, y i k^2 = 1) →
    (∀ i, (T (1 - Matrix.vecMulVec (y i) (y i))).mulVec (fun k => L k i) = 0) →
    ∃ U : Matrix b b ℝ, ∀ Y : Matrix n n ℝ, Y.IsSymm → ∀ i j,
      (∑ k, ∑ l, L k i * T Y k l * L l j) =
        (∑ r, U r i * U r j) * ∑ k, ∑ l, y i k * Y k l * y j l

theorem fibreFamilyEntries_of_positive {n m : Type} [Fintype n] [DecidableEq n] [Fintype m]
    (T : Matrix n n ℝ →ₗ[ℝ] Matrix m m ℝ)
    (hT : ∀ M, M.PosSemidef → (T M).PosSemidef) : fibreFamilyEntries T := by
  classical
  intro b _ L y hy hk
  let R := (fibrePull L).comp T
  have hp (A : Matrix n n ℝ) (hA : A.PosSemidef) : (R A).PosSemidef :=
    (hT A hA).conjTranspose_mul_mul_same L
  have hz (i : b) : R (1 - Matrix.vecMulVec (y i) (y i)) i i = 0 :=
    fibrePull_fibre_zero L _ i (hk i)
  obtain ⟨C, hC, hr⟩ := fibre_rankOne_gram_of_saturation R hp y hy hz
  obtain ⟨U, hu⟩ := fibre_tensor_entries_of_rankOne R y C hC hr
  refine ⟨U, ?_⟩
  intro Y hY i j
  have he := hu Y hY i j
  change fibrePull L (T Y) i j =
    (∑ r, U r i * U r j) * ∑ k, ∑ l, y i k * Y k l * y j l at he
  exact (fibrePull_entry L (T Y) i j).symm.trans he

noncomputable def fibreTensorColumns {n b : Type*}
    (y : b → n → ℝ) (U : Matrix b b ℝ) : Matrix (b × n) b ℝ :=
  fun q i => U q.1 i * y i q.2

theorem fibreTensorColumns_entry {n b : Type*} [Fintype n] [Fintype b] [DecidableEq b]
    (y : b → n → ℝ) (U : Matrix b b ℝ) (Y : Matrix n n ℝ) (i j : b) :
    fibrePull (fibreTensorColumns y U) ((1 : Matrix b b ℝ) ⊗ₖ Y) i j =
      (∑ r, U r i * U r j) * ∑ k, ∑ l, y i k * Y k l * y j l := by
  classical
  let L := fibreTensorColumns y U
  have h (r : b) (k : n) :
      (((1 : Matrix b b ℝ) ⊗ₖ Y) * L) (r,k) j = U r j * ∑ l, Y k l * y j l := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r]
    · simp [L, fibreTensorColumns, Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc]
    · intro s _ hs
      simp [Ne.symm hs]
    · simp
  change (L.conjTranspose * ((1 : Matrix b b ℝ) ⊗ₖ Y) * L) i j = _
  rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [h]
  simp only [Matrix.conjTranspose_apply, star_trivial, L, fibreTensorColumns, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem fibre_finite_span {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (F : Set E) :
    ∃ S : Finset E, (S : Set E) ⊆ F ∧ F ⊆ Submodule.span ℝ (S : Set E) := by
  classical
  let U (S : Finset E) := Submodule.span ℝ (S : Set E)
  have aux (k : ℕ) : ∀ S : Finset E, (S : Set E) ⊆ F →
      Module.finrank ℝ E - Module.finrank ℝ (U S) = k →
      ∃ R : Finset E, (R : Set E) ⊆ F ∧ F ⊆ U R := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro S hS hk
      by_cases hd : F ⊆ U S
      · exact ⟨S, hS, hd⟩
      obtain ⟨a, ha, hn⟩ : ∃ a ∈ F, a ∉ U S := by
        by_contra! h
        exact hd h
      let R := insert a S
      have hR : (R : Set E) ⊆ F := by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact ha
        · exact hS hv
      have hs : U S < U R := by
        have hle : U S ≤ U R :=
          Submodule.span_mono (fun _ hv => Finset.mem_insert_of_mem hv)
        apply lt_of_le_of_ne hle
        intro he
        apply hn
        rw [he]
        exact Submodule.subset_span (show a ∈ (R : Set E) from Finset.mem_insert_self a S)
      have hr := Submodule.finrank_lt_finrank_of_lt hs
      have hb : Module.finrank ℝ (U R) ≤ Module.finrank ℝ E := (U R).finrank_le
      exact ih _ (by omega : Module.finrank ℝ E - Module.finrank ℝ (U R) < k) R hR rfl
  exact aux _ ∅ (by simp) rfl

theorem fibre_finset_synthesis {m : Type*} (S : Finset (m → ℝ)) (w : m → ℝ)
    (hw : w ∈ Submodule.span ℝ (S : Set (m → ℝ))) :
    ∃ z : S → ℝ, Matrix.mulVec (fun (k : m) (i : S) => i.val k) z = w := by
  classical
  let L : Matrix m S ℝ := fun k i => i.val k
  have hr : Submodule.span ℝ (S : Set (m → ℝ)) ≤ LinearMap.range L.mulVecLin := by
    apply Submodule.span_le.mpr
    intro a ha
    let i : S := ⟨a, ha⟩
    refine ⟨fun j => if j = i then 1 else 0, ?_⟩
    funext k
    change (∑ j : S, L k j * (if j = i then 1 else 0)) = a k
    simp [mul_ite, L, i]
  exact hr hw

def fibreUnion {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (T : Matrix n n ℝ →ₗ[ℝ] Matrix m m ℝ) : Set (m → ℝ) :=
  {w | ∃ y : n → ℝ, (∑ k, y k^2 = 1) ∧ (T (1 - Matrix.vecMulVec y y)).mulVec w = 0}

theorem fibre_glueQ_scaleVec {m : Type*} [Fintype m] (A : Matrix m m ℝ)
    (v : m → ℝ) (r : ℝ) : glueQ A (r • v) = r^2 * glueQ A v := by
  simp only [glueQ, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem fibre_glueQ_sub {m : Type*} [Fintype m] (A B : Matrix m m ℝ)
    (v : m → ℝ) : glueQ (A - B) v = glueQ A v - glueQ B v := by
  simp [glueQ, mul_sub, sub_mul, Finset.sum_sub_distrib]

theorem fibre_psd_contact {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℝ) (hA : A.PosSemidef)
    (hcut : ∀ s : ℝ, 0 < s → ¬ (A - s • (1 : Matrix m m ℝ)).PosSemidef) :
    ∃ w : m → ℝ, w ≠ 0 ∧ A.mulVec w = 0 := by
  classical
  by_contra! h
  let Z := Metric.sphere (0 : m → ℝ) 1
  letI : CompactSpace Z := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let F : ℝ × Z → ℝ := fun q =>
    glueQ A q.2.val - q.1 * glueQ (1 : Matrix m m ℝ) q.2.val
  have hc (M : Matrix m m ℝ) : Continuous (fun q : ℝ × Z => glueQ M q.2.val) := by
    have hk (k : m) : Continuous (fun q : ℝ × Z => q.2.val k) :=
      (continuous_apply k).comp (continuous_subtype_val.comp continuous_snd)
    have H (S : Finset m) (g : m → ℝ × Z → ℝ) (hg : ∀ j, Continuous (g j)) :
        Continuous (fun q => ∑ j ∈ S, g j q) := by
      induction S using Finset.induction_on with
      | empty => simpa using (continuous_const : Continuous (fun _ : ℝ × Z => (0 : ℝ)))
      | insert i S hi ih =>
        simpa only [Finset.sum_insert hi, Pi.add_def] using (hg i).add ih
    let G (i j : m) (q : ℝ × Z) := q.2.val i * M i j * q.2.val j
    have hG (i j : m) : Continuous (G i j) := by
      simpa only [G, Pi.mul_def] using ((hk i).mul (continuous_const (y := M i j))).mul (hk j)
    exact H Finset.univ (fun i q => ∑ j, G i j q) (fun i => H Finset.univ (G i) (hG i))
  have hF : Continuous F := (hc A).sub (continuous_fst.mul (hc 1))
  have h0 (z : Z) : 0 < F (0,z) := by
    have hz : ‖z.val‖ = 1 := by simpa [Metric.mem_sphere] using z.property
    have hn : z.val ≠ 0 := by intro he; simp [he] at hz
    have hp := hA.dotProduct_mulVec_nonneg z.val
    have hne := mt (hA.dotProduct_mulVec_zero_iff (x := z.val)).mp (h z.val hn)
    simpa [F, glueQ_eq] using lt_of_le_of_ne hp (Ne.symm hne)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (faceSchur_pos_near F hF h0)
  let s := r/2
  have hs : 0 < s := by dsimp [s]; positivity
  have hsball : s ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs]
    dsimp [s]; linarith
  have hall : ∀ z : Z, 0 < F (s,z) := hball hsball
  apply hcut s hs
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  constructor
  · ext i j
    have hij : A j i = A i j := congrFun (congrFun hA.isHermitian i) j
    change A j i - s * (1 : Matrix m m ℝ) j i = A i j - s * (1 : Matrix m m ℝ) i j
    simp [hij, Matrix.one_apply, eq_comm]
  · intro v
    rw [← glueQ_eq, fibre_glueQ_sub, glueQ_smul]
    by_cases hv : v = 0
    · simp [hv, glueQ]
    have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let u := ‖v‖⁻¹ • v
    have hu : u ∈ Z := by
      change u ∈ Metric.sphere (0 : m → ℝ) 1
      simp [u, norm_smul, inv_mul_cancel₀ hn.ne']
    have hh := hall ⟨u, hu⟩
    change 0 < glueQ A (‖v‖⁻¹ • v) - s * glueQ (1 : Matrix m m ℝ) (‖v‖⁻¹ • v) at hh
    rw [fibre_glueQ_scaleVec, fibre_glueQ_scaleVec] at hh
    exact (pos_of_mul_pos_right (show 0 < ‖v‖⁻¹^2 *
      (glueQ A v - s * glueQ (1 : Matrix m m ℝ) v) by linarith only [hh])
      (sq_nonneg _)).le

theorem fibre_q_one {n : Type*} [Fintype n] [DecidableEq n] (a : n → ℝ) :
    glueQ (1 : Matrix n n ℝ) a = ∑ i, a i^2 := by
  simp [glueQ, Matrix.one_apply, mul_ite, ite_mul, pow_two]

theorem fibre_threshold_common_kernel {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (T : Matrix n n ℝ →ₗ[ℝ] Matrix m m ℝ)
    (hT : ∀ M, M.PosSemidef → (T M).PosSemidef) (hI : T 1 = 1)
    (B : Matrix m m ℝ)
    (hiff : ∀ H : Matrix n n ℝ, H.IsSymm → (H.PosSemidef ↔ (T H + B).PosSemidef))
    (y : n → ℝ) (hy : ∑ k, y k^2 = 1) :
    ∃ w : m → ℝ, w ≠ 0 ∧ (T (1 - Matrix.vecMulVec y y)).mulVec w = 0 ∧
      B.mulVec w = 0 := by
  let D : Matrix n n ℝ := 1 - Matrix.vecMulVec y y
  have symD : D.IsSymm := by
    ext i j
    change (1 : Matrix n n ℝ) j i - y j * y i = (1 : Matrix n n ℝ) i j - y i * y j
    simp [Matrix.one_apply, eq_comm, mul_comm]
  have hD : D.PosSemidef := by
    apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    refine ⟨?_, ?_⟩
    · ext i j
      exact congrFun (congrFun symD i) j
    · intro a
      rw [← glueQ_eq]
      change 0 ≤ glueQ (1 - Matrix.vecMulVec y y) a
      rw [fibre_glueQ_sub, fibre_q_one, fibre_q_outer]
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a y
      simpa only [hy, mul_one] using sub_nonneg.mpr h
  have hB : B.PosSemidef := by
    simpa using (hiff 0 (by simp [Matrix.IsSymm])).mp Matrix.PosSemidef.zero
  have hneg (s : ℝ) (hs : 0 < s) : ¬ (D - s • (1 : Matrix n n ℝ)).PosSemidef := by
    intro h
    have hp := h.dotProduct_mulVec_nonneg y
    rw [← glueQ_eq, fibre_glueQ_sub, glueQ_smul] at hp
    have hDy : glueQ D y = 0 := by
      change glueQ (1 - Matrix.vecMulVec y y) y = 0
      rw [fibre_glueQ_sub, fibre_q_one, fibre_q_outer]
      simpa only [← pow_two, hy] using (show (1 : ℝ) - 1^2 = 0 by norm_num)
    rw [hDy, fibre_q_one, hy] at hp
    linarith
  have hcut (s : ℝ) (hs : 0 < s) : ¬ (T D + B - s • (1 : Matrix m m ℝ)).PosSemidef := by
    intro h
    apply hneg s hs
    apply (hiff _ ?_).mpr
    · simpa only [map_sub, map_smul, hI, sub_add_eq_add_sub] using h
    · ext i j
      have hh := congrFun (congrFun symD i) j
      change D j i - s * (1 : Matrix n n ℝ) j i = D i j - s * (1 : Matrix n n ℝ) i j
      change D j i = D i j at hh
      simp [hh, Matrix.one_apply, eq_comm]
  obtain ⟨w, hw, hk⟩ := fibre_psd_contact _ ((hT D hD).add hB) hcut
  have hs0 : glueQ (T D + B) w = 0 := by simp [glueQ_eq, hk]
  rw [glueQ_add, glueQ_eq, glueQ_eq] at hs0
  have h1 := (hT D hD).dotProduct_mulVec_nonneg w
  have h2 := hB.dotProduct_mulVec_nonneg w
  exact ⟨w, hw, (hT D hD).dotProduct_mulVec_zero_iff.mp (by linarith only [hs0, h2, h1]),
    hB.dotProduct_mulVec_zero_iff.mp (by linarith only [hs0, h2, h1])⟩

private theorem fibre_sqsum_pos {n : Type*} [Fintype n] {v : n → ℝ} (hv : v ≠ 0) :
    0 < ∑ k, v k^2 := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  exact (sq_pos_of_ne_zero hi).trans_le
    (Finset.single_le_sum (fun k _ => sq_nonneg (v k)) (Finset.mem_univ i))

theorem fibre_eval_of_family {n m : Type} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (T : Matrix n n ℝ →ₗ[ℝ] Matrix m m ℝ)
    (hI : T 1 = 1) (hrep : fibreFamilyEntries T)
    (y : n → ℝ) (hy : ∑ k, y k^2 = 1) (w : m → ℝ)
    (hk : (T (1 - Matrix.vecMulVec y y)).mulVec w = 0)
    (H : Matrix n n ℝ) (hH : H.IsSymm) :
    glueQ (T H) w = (∑ k, w k^2) * glueQ H y := by
  obtain ⟨U, hU⟩ := hrep Unit (fun k _ => w k) (fun _ => y) (fun _ => hy) (fun _ => hk)
  have he (M : Matrix n n ℝ) (hM : M.IsSymm) :
      glueQ (T M) w = (U () () * U () ()) * glueQ M y := by
    simpa [glueQ] using hU M hM () ()
  have h1 := he 1 (by simp [Matrix.IsSymm])
  rw [hI, fibre_q_one, fibre_q_one, hy, mul_one] at h1
  rw [h1, he H hH]

open scoped Classical in
theorem fibre_compressed_threshold {n m : Type}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (T : Matrix n n ℝ →ₗ[ℝ] Matrix m m ℝ)
    (hT : ∀ M, M.PosSemidef → (T M).PosSemidef) (hI : T 1 = 1) :
    ∃ S : Finset (m → ℝ), ∃ y : S → n → ℝ, ∃ U : Matrix S S ℝ,
      let L : Matrix m S ℝ := fun k i => i.val k
      let J := fibreTensorColumns y U
      (S : Set (m → ℝ)) ⊆ fibreUnion T ∧
      (∀ w ∈ Submodule.span ℝ (fibreUnion T), ∃ z, L.mulVec z = w) ∧
      (∀ Y : Matrix n n ℝ, Y.IsSymm →
        fibrePull L (T Y) = fibrePull J ((1 : Matrix S S ℝ) ⊗ₖ Y)) ∧
      (∀ z : S → ℝ, glueQ (1 : Matrix m m ℝ) (L.mulVec z) =
        glueQ (1 : Matrix (S × n) (S × n) ℝ) (J.mulVec z)) ∧
      ∀ (c : Type) [Fintype c] (Q : Matrix n n ℝ) (V : Matrix c m ℝ), Q.IsSymm →
        (∀ Y : Matrix n n ℝ, Y.IsSymm → ((Y-Q).PosSemidef ↔
          (T Y - V.conjTranspose * V).PosSemidef)) →
        ∀ Y : Matrix n n ℝ, Y.IsSymm → ((Y-Q).PosSemidef ↔
          (fibrePull J ((1 : Matrix S S ℝ) ⊗ₖ Y) -
            (V * L).conjTranspose * (V * L)).PosSemidef) := by
  classical
  have hrep := fibreFamilyEntries_of_positive T hT
  obtain ⟨S, hs, hcov⟩ := fibre_finite_span (fibreUnion T)
  let L : Matrix m S ℝ := fun k i => i.val k
  have hlabel (i : S) : ∃ y : n → ℝ, (∑ k, y k^2 = 1) ∧
      (T (1 - Matrix.vecMulVec y y)).mulVec i.val = 0 := hs i.property
  choose y hy hk using hlabel
  obtain ⟨U, hU⟩ := hrep S L y hy hk
  let J := fibreTensorColumns y U
  have hspan (w) (hw : w ∈ Submodule.span ℝ (fibreUnion T)) : ∃ z, L.mulVec z = w :=
    fibre_finset_synthesis S w ((Submodule.span_le.mpr hcov) hw)
  have hall (Y : Matrix n n ℝ) (hY : Y.IsSymm) :
      fibrePull L (T Y) = fibrePull J ((1 : Matrix S S ℝ) ⊗ₖ Y) := by
    ext i j
    exact (fibrePull_entry L (T Y) i j).trans
      ((hU Y hY i j).trans (fibreTensorColumns_entry y U Y i j).symm)
  refine ⟨S, y, U, hs, hspan, hall, ?_, ?_⟩
  · have h := hall 1 (by simp [Matrix.IsSymm])
    rw [hI, Matrix.one_kronecker_one] at h
    intro z
    exact (fibrePull_q L (1 : Matrix m m ℝ) z).symm.trans
      ((congrArg (fun A : Matrix S S ℝ => glueQ A z) h).trans
        (fibrePull_q J (1 : Matrix (S × n) (S × n) ℝ) z))
  · intro c _ Q V hQ hiff Y hY
    let B := T Q - V.conjTranspose * V
    have hshift (H : Matrix n n ℝ) (hH : H.IsSymm) :
        H.PosSemidef ↔ (T H + B).PosSemidef := by
      simpa only [B, add_sub_cancel_right, map_add, add_sub_assoc] using hiff (H+Q) (hH.add hQ)
    have hg : fibrePull L (V.conjTranspose * V) = (V * L).conjTranspose * (V * L) := by
      simp [fibrePull, Matrix.mul_assoc]
    rw [← hall Y hY, ← hg, ← map_sub]
    constructor
    · intro h
      exact ((hiff Y hY).mp h).conjTranspose_mul_mul_same L
    · intro h
      apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
      refine ⟨?_, ?_⟩
      · ext i j
        exact congrFun (congrFun (hY.sub hQ) i) j
      intro v
      rw [← glueQ_eq]
      by_cases hv : v = 0
      · simp [hv, glueQ]
      have hp := fibre_sqsum_pos hv
      let r := (Real.sqrt (∑ k, v k^2))⁻¹
      have hr : 0 < r := inv_pos.mpr (Real.sqrt_pos.mpr hp)
      let a := r • v
      have ha : ∑ k, a k^2 = 1 := by
        simp only [a, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
        simpa only [r, inv_pow, Real.sq_sqrt hp.le] using inv_mul_cancel₀ hp.ne'
      obtain ⟨w, hw, hk', hb⟩ := fibre_threshold_common_kernel T hT hI B hshift a ha
      have hwF : w ∈ fibreUnion T := ⟨a, ha, hk'⟩
      obtain ⟨z, hz⟩ := hspan w (Submodule.subset_span hwF)
      have ht := h.dotProduct_mulVec_nonneg z
      rw [← glueQ_eq, fibrePull_q, hz] at ht
      have he : T Y - V.conjTranspose * V = T (Y-Q) + B := by
        dsimp only [B]
        rw [map_sub]
        abel
      have hBw : glueQ B w = 0 := by simp [glueQ_eq, hb]
      rw [he, glueQ_add, hBw, add_zero,
        fibre_eval_of_family T hI hrep a ha w hk' (Y-Q) (hY.sub hQ)] at ht
      have haa := nonneg_of_mul_nonneg_right ht (fibre_sqsum_pos hw)
      change 0 ≤ glueQ (Y-Q) (r • v) at haa
      rw [fibre_glueQ_scaleVec] at haa
      exact nonneg_of_mul_nonneg_right haa (sq_pos_of_pos hr)
```
