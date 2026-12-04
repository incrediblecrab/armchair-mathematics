```lean
theorem cliff_det_cont {m : Type} [Fintype m] [DecidableEq m]
    (M : ℝ → Matrix m m ℝ) (hm : ∀ i j, Continuous fun t => M t i j) :
    Continuous fun t => (M t).det := by
  have hM : Continuous M := continuous_pi fun i => continuous_pi fun j => hm i j
  first
  | exact hM.matrix_det
  | fun_prop
  | simp only [Matrix.det_apply]; fun_prop

theorem cliff_det_extend {n k : Type} [Fintype n] [Fintype k]
    [DecidableEq n] [DecidableEq k] (U : Matrix (n × k) k ℝ) (a : ℝ)
    (hon : ∀ L : Matrix n n ℝ, L.IsSymm → L.det ≠ 0 →
      (Matrix.kroneckerMap (· * ·) L (1 : Matrix k k ℝ) + a • (U * U.transpose)).det =
        (L.det + a * L.adjugate.trace) ^ Fintype.card k)
    (L : Matrix n n ℝ) (hL : L.IsSymm) :
    (Matrix.kroneckerMap (· * ·) L (1 : Matrix k k ℝ) + a • (U * U.transpose)).det =
      (L.det + a * L.adjugate.trace) ^ Fintype.card k := by
  classical
  let T (t : ℝ) := Matrix.scalar n t + L
  let p := (-L).charpoly
  have hfin : {t : ℝ | p.IsRoot t}.Finite :=
    Polynomial.finite_setOf_isRoot ((-L).charpoly_monic.ne_zero)
  have hd : Dense {t : ℝ | p.IsRoot t}ᶜ := by
    first
    | exact hfin.countable.dense_compl
    | apply Metric.dense_iff.mpr
      intro x ε hε
      have hI : ¬ Set.Ioo x (x + ε) ⊆ {t : ℝ | p.IsRoot t} := by
        intro hi
        exact (Set.Ioo_infinite (show x < x + ε by linarith)) (hfin.subset hi)
      obtain ⟨y, hy, hn⟩ := Set.not_subset.mp hI
      refine ⟨y, hn, ?_⟩
      rw [Real.dist_eq]
      exact abs_lt.mpr ⟨by linarith [hy.1, hy.2], by linarith [hy.1, hy.2]⟩
  have hT (i j : n) : Continuous fun t => T t i j := by
    by_cases h : i = j <;>
      simp [T, Matrix.scalar_apply, Matrix.diagonal_apply, h, Matrix.add_apply] <;> fun_prop
  have hadj (i j : n) : Continuous fun t => (T t).adjugate i j := by
    simp only [Matrix.adjugate_apply]
    apply cliff_det_cont
    intro r c
    by_cases h : r = j
    · subst r
      simp [Matrix.updateRow]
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
    apply hon
    · change (Matrix.scalar n t + L).transpose = Matrix.scalar n t + L
      simp [Matrix.scalar_apply, Matrix.transpose_add, show L.transpose = L from hL]
    · change p.eval t ≠ 0 at ht
      simpa [p, Matrix.eval_charpoly, T] using ht
  simpa [f, g, T] using congrFun (Continuous.ext_on hd hf hg he) 0
```
