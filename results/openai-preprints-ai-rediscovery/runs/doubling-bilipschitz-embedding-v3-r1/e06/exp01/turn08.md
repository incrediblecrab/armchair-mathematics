```lean
open scoped Matrix

namespace GramTests

def gap {X : Type*} (G : Matrix X X ℝ) (x y : X) : ℝ :=
  G x x + G y y - G x y - G y x

private theorem factor {X : Type*} [Fintype X] [DecidableEq X]
    (G : Matrix X X ℝ) (hG : G.PosSemidef) :
    ∃ B : Matrix X X ℝ, G = Bᴴ * B := by
  let U := Unitary.conjStarAlgAut ℝ (Matrix X X ℝ) hG.isHermitian.eigenvectorUnitary
  let d (i : X) := Real.sqrt (hG.isHermitian.eigenvalues i)
  have hd : (Matrix.diagonal d)ᴴ = Matrix.diagonal d := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [Matrix.conjTranspose_apply]
    · simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply, hij, Ne.symm hij]
  have he : (Matrix.diagonal d)ᴴ * Matrix.diagonal d =
      Matrix.diagonal (RCLike.ofReal ∘ hG.isHermitian.eigenvalues) := by
    rw [hd, Matrix.diagonal_mul_diagonal]
    apply congrArg Matrix.diagonal
    funext i
    exact Real.mul_self_sqrt (hG.eigenvalues_nonneg i)
  refine ⟨U (Matrix.diagonal d), ?_⟩
  calc
    G = U (Matrix.diagonal (RCLike.ofReal ∘ hG.isHermitian.eigenvalues)) :=
      hG.isHermitian.spectral_theorem
    _ = U ((Matrix.diagonal d)ᴴ * Matrix.diagonal d) := congrArg U he.symm
    _ = (U (Matrix.diagonal d))ᴴ * U (Matrix.diagonal d) := by
      change U (star (Matrix.diagonal d) * Matrix.diagonal d) =
        star (U (Matrix.diagonal d)) * U (Matrix.diagonal d)
      rw [map_mul, map_star]

theorem gram_dist {J X : Type*} [Fintype J] (B : Matrix J X ℝ) (x y : X) :
    dist (WithLp.toLp 2 (B.col x) : EuclideanSpace ℝ J) (WithLp.toLp 2 (B.col y)) ^ 2 =
      gap (Bᴴ * B) x y := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp only [gap, Matrix.col_apply, Real.dist_eq, sq_abs, Matrix.mul_apply,
    Matrix.conjTranspose_apply, star_trivial, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

theorem realize {X : Type*} [Fintype X] (G : Matrix X X ℝ) (hG : G.PosSemidef) :
    ∃ f : X → EuclideanSpace ℝ (Fin G.rank), ∀ x y, dist (f x) (f y)^2 = gap G x y := by
  classical
  obtain ⟨B,hB⟩ := factor G hG
  let W := Submodule.span ℝ (Set.range B.col)
  let e := (WithLp.linearEquiv 2 ℝ (X → ℝ)).symm
  let V := W.map e.toLinearMap
  have hd : Module.finrank ℝ V = G.rank := calc
    Module.finrank ℝ V = Module.finrank ℝ W := (e.submoduleMap W).finrank_eq.symm
    _ = B.rank := B.rank_eq_finrank_span_cols.symm
    _ = G.rank := by rw [hB, Matrix.rank_conjTranspose_mul_self]
  let p (x : X) : V := ⟨e (B.col x), ⟨B.col x, Submodule.subset_span ⟨x,rfl⟩, rfl⟩⟩
  let F (j : ℕ) : Prop :=
    ∃ f : X → EuclideanSpace ℝ (Fin j), ∀ x y, dist (f x) (f y)^2 = gap G x y
  change F G.rank
  refine Eq.mp (congrArg F hd) ?_
  refine ⟨fun x => (stdOrthonormalBasis ℝ V).repr (p x), fun x y => ?_⟩
  rw [LinearIsometryEquiv.dist_map, Subtype.dist_eq, hB]
  exact gram_dist B x y

theorem sparse_psd_iff {X : Type*} [Fintype X] [PseudoMetricSpace X]
    (E : X → Finset X) (k : ℕ) (T : ℝ) (hT : 0 ≤ T) :
    (∃ j ≤ k, ∃ f : X → EuclideanSpace ℝ (Fin j), ∀ x, ∀ y ∈ E x,
      dist x y ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ T * dist x y) ↔
    ∃ G : Matrix X X ℝ, G.PosSemidef ∧ G.rank ≤ k ∧ ∀ x, ∀ y ∈ E x,
      dist x y ^ 2 ≤ gap G x y ∧ gap G x y ≤ (T * dist x y)^2 := by
  classical
  constructor
  · rintro ⟨j,hj,f,hf⟩
    let B : Matrix (Fin j) X ℝ := fun i x => (f x).ofLp i
    have hr : B.rank ≤ j := by simpa using B.rank_le_card_height
    refine ⟨Bᴴ * B, Matrix.posSemidef_conjTranspose_mul_self B,
      (Matrix.rank_conjTranspose_mul_self B).le.trans (hr.trans hj), ?_⟩
    intro x y he
    have hd : dist (f x) (f y)^2 = gap (Bᴴ * B) x y := gram_dist B x y
    rw [← hd]
    exact ⟨pow_le_pow_left₀ dist_nonneg (hf x y he).1 2,
      pow_le_pow_left₀ dist_nonneg (hf x y he).2 2⟩
  · rintro ⟨G,hG,hk,hedge⟩
    obtain ⟨f,hf⟩ := realize G hG
    refine ⟨G.rank,hk,f,?_⟩
    have unsq {a b : ℝ} (hb : 0 ≤ b) (hs : a^2 ≤ b^2) : a ≤ b := by
      by_contra! h
      nlinarith only [hs, mul_pos (sub_pos.mpr h) (show 0 < a+b by linarith only [h,hb])]
    intro x y he
    have H := hedge x y he
    rw [← hf x y] at H
    exact ⟨unsq dist_nonneg H.1, unsq (mul_nonneg hT dist_nonneg) H.2⟩

end GramTests
```
