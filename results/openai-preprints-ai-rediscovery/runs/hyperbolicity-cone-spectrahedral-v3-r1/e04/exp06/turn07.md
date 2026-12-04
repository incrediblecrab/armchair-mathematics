```lean
noncomputable def cliffStack {n k : Type} (Q : n → Matrix k k ℝ) :
    Matrix (n × k) k ℝ := fun i j => Q i.1 i.2 j

theorem cliffStack_trace {n k : Type} [Fintype n] [Fintype k]
    [DecidableEq n] [DecidableEq k] (Q : n → Matrix k k ℝ)
    (hQ : ∀ i j, (Q i).transpose * Q j + (Q j).transpose * Q i =
      if i = j then (2 : ℝ) • 1 else 0)
    (B : Matrix n n ℝ) (hB : B.IsSymm) :
    (cliffStack Q).transpose *
      Matrix.kroneckerMap (· * ·) B (1 : Matrix k k ℝ) * cliffStack Q =
      B.trace • 1 := by
  classical
  have hm (i : n) (a b : k) :
      (Matrix.kroneckerMap (· * ·) B (1 : Matrix k k ℝ) * cliffStack Q) (i,a) b =
        ∑ j, B i j * Q j a b := by
    simp [Matrix.mul_apply, Fintype.sum_prod_type, cliffStack, Matrix.one_apply, mul_ite, ite_mul]
  ext a b
  let G (i j : n) := ((Q i).transpose * Q j) a b
  have he : ((cliffStack Q).transpose *
      Matrix.kroneckerMap (· * ·) B (1 : Matrix k k ℝ) * cliffStack Q) a b =
      ∑ i, ∑ j, B i j * G i j := by
    rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    simp only [hm, Matrix.transpose_apply, cliffStack, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    simp only [G, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    ring
  have hs : (∑ i, ∑ j, B i j * G i j) = ∑ i, ∑ j, B i j * G j i := by
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [show B j i = B i j from congrFun (congrFun hB i) j]
  have hg (i j : n) : G i j + G j i =
      if i = j then 2 * (1 : Matrix k k ℝ) a b else 0 := by
    have h := congrFun (congrFun (hQ i j) a) b
    by_cases hij : i = j <;> simpa [G, hij, Matrix.add_apply] using h
  have hd : (∑ i, ∑ j, B i j * G i j) + (∑ i, ∑ j, B i j * G i j) =
      B.trace * (2 * (1 : Matrix k k ℝ) a b) := calc
    _ = ∑ i, ∑ j, B i j * (G i j + G j i) := by
      simp only [mul_add, Finset.sum_add_distrib]
      rw [← hs]
    _ = _ := by simp [hg, mul_ite, Matrix.trace, Matrix.diag, Finset.sum_mul]
  rw [he]
  change _ = B.trace * (1 : Matrix k k ℝ) a b
  linarith only [hd]

noncomputable def cliffQ : Fin 3 → Matrix (Fin 4) (Fin 4) ℝ :=
  ![1, !![0,-1,0,0; 1,0,0,0; 0,0,0,-1; 0,0,1,0],
       !![0,0,-1,0; 0,0,0,1; 1,0,0,0; 0,-1,0,0]]

set_option maxHeartbeats 8000000 in
theorem cliffQ_rel (i j : Fin 3) :
    (cliffQ i).transpose * cliffQ j + (cliffQ j).transpose * cliffQ i =
      if i = j then (2 : ℝ) • 1 else 0 := by
  fin_cases i <;> fin_cases j <;> ext a b : 1 <;> fin_cases a <;> fin_cases b <;>
    norm_num [cliffQ, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply,
      Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply]

theorem cliff_rank_update {n k : Type} [Fintype n] [Fintype k]
    [DecidableEq n] [DecidableEq k] {𝕜 : Type} [Field 𝕜]
    (M T : Matrix n n 𝕜) (U : Matrix n k 𝕜) (a c : 𝕜)
    (hT : M * T = 1) (hc : U.transpose * T * U = c • 1) :
    (M + a • (U * U.transpose)).det = M.det * (1 + a * c) ^ Fintype.card k := by
  classical
  have hf : M + a • (U * U.transpose) = M * (1 + (a • (T * U)) * U.transpose) := by
    simp [Matrix.mul_add, Matrix.smul_mul, ← Matrix.mul_assoc, hT]
  rw [hf, Matrix.det_mul, Matrix.det_one_add_mul_comm, Matrix.mul_smul,
    ← Matrix.mul_assoc, hc, smul_smul]
  have hs : (1 : Matrix k k 𝕜) + (a * c) • 1 = (1 + a * c) • 1 := by
    rw [add_smul, one_smul]
  simp [hs]

theorem cliff_det_on_units {n k : Type} [Fintype n] [Fintype k]
    [DecidableEq n] [DecidableEq k] (U : Matrix (n × k) k ℝ)
    (hc : ∀ B : Matrix n n ℝ, B.IsSymm →
      U.transpose * Matrix.kroneckerMap (· * ·) B (1 : Matrix k k ℝ) * U = B.trace • 1)
    (L : Matrix n n ℝ) (hL : L.IsSymm) (hn : L.det ≠ 0) (a : ℝ) :
    (Matrix.kroneckerMap (· * ·) L (1 : Matrix k k ℝ) + a • (U * U.transpose)).det =
      (L.det + a * L.adjugate.trace) ^ Fintype.card k := by
  let B := L.det⁻¹ • L.adjugate
  have hB : B.IsSymm := by
    change (L.det⁻¹ • L.adjugate).transpose = _
    rw [Matrix.transpose_smul, Matrix.adjugate_transpose, hL]
  have hi : L * B = 1 := by
    simp [B, Matrix.mul_adjugate, smul_smul, hn]
  have hT : Matrix.kroneckerMap (· * ·) L (1 : Matrix k k ℝ) *
      Matrix.kroneckerMap (· * ·) B (1 : Matrix k k ℝ) = 1 := by
    rw [← Matrix.mul_kronecker_mul, hi, one_mul, Matrix.one_kronecker_one]
  rw [cliff_rank_update _ _ U a _ hT (hc B hB), Matrix.det_kronecker,
    Matrix.det_one, one_pow, mul_one, ← mul_pow]
  congr 1
  simp only [B, Matrix.trace_smul, smul_eq_mul]
  field_simp [hn]

theorem cliff_det_cont {m : Type} [Fintype m] [DecidableEq m]
    (M : ℝ → Matrix m m ℝ) (hm : ∀ i j, Continuous fun t => M t i j) :
    Continuous fun t => (M t).det := by
  have hM : Continuous M := continuous_pi fun i => continuous_pi fun j => hm i j
  exact hM.matrix_det

theorem cliff_det_all {n k : Type} [Fintype n] [Fintype k]
    [DecidableEq n] [DecidableEq k] (U : Matrix (n × k) k ℝ)
    (hc : ∀ B : Matrix n n ℝ, B.IsSymm →
      U.transpose * Matrix.kroneckerMap (· * ·) B (1 : Matrix k k ℝ) * U = B.trace • 1)
    (L : Matrix n n ℝ) (hL : L.IsSymm) (a : ℝ) :
    (Matrix.kroneckerMap (· * ·) L (1 : Matrix k k ℝ) + a • (U * U.transpose)).det =
      (L.det + a * L.adjugate.trace) ^ Fintype.card k := by
  classical
  let T (t : ℝ) := Matrix.scalar n t + L
  let p := (-L).charpoly
  have hfin : {t : ℝ | p.IsRoot t}.Finite :=
    Polynomial.finite_setOfPred_isRoot ((-L).charpoly_monic.ne_zero)
  have hd : Dense {t : ℝ | p.IsRoot t}ᶜ := by
    apply Metric.dense_iff.mpr
    intro x ε hε
    have hI : ¬ Set.Ioo x (x + ε) ⊆ {t : ℝ | p.IsRoot t} := by
      intro hi
      exact (Set.Ioo_infinite (show x < x + ε by linarith)) (hfin.subset hi)
    obtain ⟨y, hy, hn⟩ := Set.not_subset.mp hI
    refine ⟨y, ?_, hn⟩
    rw [Metric.mem_ball, Real.dist_eq]
    exact abs_lt.mpr ⟨by linarith [hy.1, hy.2], by linarith [hy.1, hy.2]⟩
  have hT (i j : n) : Continuous fun t => T t i j := by
    by_cases h : i = j <;> simp [T, Matrix.scalar_apply, h, Matrix.add_apply] <;> fun_prop
  have hadj (i j : n) : Continuous fun t => (T t).adjugate i j := by
    simp only [Matrix.adjugate_apply]
    apply cliff_det_cont
    intro r c
    by_cases h : r = j
    · subst r
      simp [Matrix.updateRow, Function.update]
      exact continuous_const
    · simpa [Matrix.updateRow, Function.update, h, Ne.symm h] using hT r c
  have htr : Continuous fun t => (T t).adjugate.trace := by
    unfold Matrix.trace Matrix.diag
    fun_prop
  let f (t : ℝ) := (Matrix.kroneckerMap (· * ·) (T t) (1 : Matrix k k ℝ) +
    a • (U * U.transpose)).det
  let g (t : ℝ) := ((T t).det + a * (T t).adjugate.trace) ^ Fintype.card k
  have hf : Continuous f := by
    apply cliff_det_cont
    intro ⟨i,r⟩ ⟨j,s⟩
    exact ((hT i j).mul continuous_const).add continuous_const
  have hg : Continuous g := ((cliff_det_cont T hT).add (continuous_const.mul htr)).pow _
  have he : Set.EqOn f g {t : ℝ | p.IsRoot t}ᶜ := by
    intro t ht
    apply cliff_det_on_units U hc
    · change (Matrix.scalar n t + L).transpose = Matrix.scalar n t + L
      simp [Matrix.scalar_apply, Matrix.transpose_add, show L.transpose = L from hL]
    · change p.eval t ≠ 0 at ht
      simpa [p, Matrix.eval_charpoly, T] using ht
  simpa [f, g, T] using congrFun (Continuous.ext_on hd hf hg he) 0

noncomputable def cliffProj : Matrix (Fin 3 × Fin 4) (Fin 3 × Fin 4) ℝ :=
  (1 / 3 : ℝ) • (cliffStack cliffQ * (cliffStack cliffQ).transpose)

theorem cliff_stack_gram :
    (cliffStack cliffQ).transpose * cliffStack cliffQ = (3 : ℝ) • 1 := by
  have h := cliffStack_trace cliffQ cliffQ_rel (1 : Matrix (Fin 3) (Fin 3) ℝ)
    (by change (1 : Matrix (Fin 3) (Fin 3) ℝ).transpose = 1; simp)
  simpa [Matrix.one_kronecker_one] using h

theorem cliffProj_idempotent : cliffProj * cliffProj = cliffProj := by
  let U := cliffStack cliffQ
  have hU : U.transpose * U = (3 : ℝ) • 1 := cliff_stack_gram
  have hh : (U * U.transpose) * (U * U.transpose) = (3 : ℝ) • (U * U.transpose) := calc
    _ = U * (U.transpose * U) * U.transpose := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hU, Matrix.mul_smul]; simp [Matrix.smul_mul]
  change ((1/3 : ℝ) • (U * U.transpose)) * ((1/3 : ℝ) • (U * U.transpose)) = _
  rw [Matrix.smul_mul, Matrix.mul_smul, hh, smul_smul, smul_smul]
  unfold cliffProj
  norm_num [U]

theorem cliff_remaining_idempotent :
    (1 - cliffProj) * (1 - cliffProj) = 1 - cliffProj := by
  rw [sub_mul, one_mul, mul_sub, mul_one, cliffProj_idempotent, sub_self, sub_zero]

noncomputable def cliffL (x y u s z : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(x+z)+s,s,s; s,(y+z)+s,s; s,s,(u+z)+s]

noncomputable def cliffF (x y u s : ℝ) : Polynomial ℝ :=
  let X₁ := Polynomial.C x + Polynomial.X
  let X₂ := Polynomial.C y + Polynomial.X
  let X₃ := Polynomial.C u + Polynomial.X
  X₁ * X₂ * X₃ + Polynomial.C s * (X₁ * X₂ + X₁ * X₃ + X₂ * X₃)

noncomputable def cliffK (x y u s z w : ℝ) : Matrix (Fin 3 × Fin 4) (Fin 3 × Fin 4) ℝ :=
  Matrix.kroneckerMap (· * ·) (cliffL x y u s z) (1 : Matrix (Fin 4) (Fin 4) ℝ) +
    (w - z) • cliffProj

theorem cliff_split_det (x y u s z w : ℝ) :
    (cliffK x y u s z w).det =
      ((cliffF x y u s).eval z + (w-z) * (cliffF x y u s).derivative.eval z / 3)^4 := by
  let L := cliffL x y u s z
  have hL : L.IsSymm := by
    change L.transpose = L
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hF : L.det = (cliffF x y u s).eval z := by
    simpa [L, cliffL, cliffF] using graphCubic_det (x+z) (y+z) (u+z) s
  have hd : L.adjugate.trace = (cliffF x y u s).derivative.eval z := by
    simp [L, cliffL, cliffF, Matrix.adjugate_fin_three, Matrix.trace, Matrix.diag,
      Fin.sum_univ_succ, Polynomial.derivative_mul]
    ring
  unfold cliffK cliffProj
  rw [smul_smul, cliff_det_all (cliffStack cliffQ) (cliffStack_trace cliffQ cliffQ_rel) L hL,
    hF, hd, Fintype.card_fin]
  ring

theorem cliff_split_at_direction : cliffK 0 0 0 0 1 1 = 1 := by
  have h : cliffL 0 0 0 0 1 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [cliffL, Matrix.one_apply]
  simp [cliffK, h]
```
