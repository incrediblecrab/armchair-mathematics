```lean
namespace OrthogonalWalk

private theorem squareSum {I : Type*} [Fintype I] (a : I → ℝ) :
    (∑ i, a i)^2 = ∑ ij : I × I, a ij.1 * a ij.2 := by
  rw [Fintype.sum_prod_type, sq, Finset.sum_mul]
  simp only [Finset.mul_sum]

private theorem traceBound {k : ℕ} (a : Fin k → ℝ) :
    (∑ t, a t)^2 ≤ (k : ℝ) * ∑ t, (a t)^2 := by
  calc
    _ = ∑ i, ∑ j, a i * a j := by rw [squareSum, Fintype.sum_prod_type]
    _ ≤ ∑ i : Fin k, ∑ j : Fin k, ((a i)^2 + (a j)^2) / 2 := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      nlinarith only [sq_nonneg (a i - a j)]
    _ = _ := by
      simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum]
      ring

private theorem gramBudget {n k : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin k)) :
    (∑ i, ‖v i‖^2)^2 ≤
      (k : ℝ) * ∑ i, ∑ j, (inner ℝ (v i) (v j))^2 := by
  classical
  let a (i : Fin n) (t : Fin k) : ℝ := v i t
  have ip (i j : Fin n) : inner ℝ (v i) (v j) = ∑ t, a i t * a j t := by
    change (∑ t, a j t * a i t) = _
    exact Finset.sum_congr rfl fun t _ => mul_comm ..
  let B (t u : Fin k) := ∑ i, a i t * a i u
  have tr : (∑ i, ‖v i‖^2) = ∑ t, B t t := by
    simp_rw [← real_inner_self_eq_norm_sq, ip]
    exact Finset.sum_comm
  let W (ij : Fin n × Fin n) (tu : Fin k × Fin k) :=
    (a ij.1 tu.1 * a ij.1 tu.2) * (a ij.2 tu.1 * a ij.2 tu.2)
  have gram : (∑ t, ∑ u, (B t u)^2) = ∑ i, ∑ j, (inner ℝ (v i) (v j))^2 := by
    calc
      _ = ∑ tu : Fin k × Fin k, (B tu.1 tu.2)^2 := by rw [Fintype.sum_prod_type]
      _ = ∑ tu : Fin k × Fin k, ∑ ij : Fin n × Fin n, W ij tu := by
        apply Finset.sum_congr rfl
        intro tu _
        exact squareSum (fun i => a i tu.1 * a i tu.2)
      _ = ∑ ij : Fin n × Fin n, ∑ tu : Fin k × Fin k, W ij tu := Finset.sum_comm
      _ = ∑ ij : Fin n × Fin n, (inner ℝ (v ij.1) (v ij.2))^2 := by
        apply Finset.sum_congr rfl
        intro ij _
        rw [ip, squareSum]
        apply Finset.sum_congr rfl
        intro tu _
        dsimp [W]
        ring
      _ = _ := by rw [Fintype.sum_prod_type]
  have diag (t : Fin k) : (B t t)^2 ≤ ∑ u, (B t u)^2 :=
    Finset.single_le_sum (f := fun u => (B t u)^2)
      (fun u _ => sq_nonneg _) (Finset.mem_univ t)
  rw [tr, ← gram]
  exact (traceBound _).trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (fun t _ => diag t)) (Nat.cast_nonneg k))

private theorem rectangle {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b c d : E) :
    2 * inner ℝ (b-a) (d-c) =
      dist b c ^ 2 + dist a d ^ 2 - dist b d ^ 2 - dist a c ^ 2 := by
  simp only [dist_eq_norm, norm_sub_sq_real, inner_sub_left, inner_sub_right]
  ring

theorem orthogonal_walk_dimension {n k : ℕ} (δ : ℝ) (hδ : 0 ≤ δ)
    (f : ℕ → EuclideanSpace ℝ (Fin k))
    (chart : ∀ i j : ℕ, i ≤ j → j ≤ n →
      (j : ℝ) - (i : ℝ) ≤ dist (f i) (f j)^2 ∧
      dist (f i) (f j)^2 ≤ (1+δ) * ((j : ℝ) - (i : ℝ))) :
    (n : ℝ) ≤ (k : ℝ) * ((1+δ)^2 + (n : ℝ)^3 * δ^2) := by
  classical
  let v (i : Fin n) := f (i.val+1) - f i.val
  have edge (i : Fin n) : 1 ≤ ‖v i‖^2 ∧ ‖v i‖^2 ≤ 1+δ := by
    have H := chart i.val (i.val+1) (by omega) i.isLt
    rw [dist_comm (f i.val) (f (i.val+1)), dist_eq_norm] at H
    push_cast at H
    dsimp [v]
    constructor <;> nlinarith only [H.1, H.2]
  have cross (i j : Fin n) (hlt : i.val < j.val) :
      |inner ℝ (v i) (v j)| ≤ δ*(n : ℝ) := by
    have A := chart (i.val+1) j.val hlt j.isLt.le
    have B := chart i.val (j.val+1) (by omega) j.isLt
    have C := chart (i.val+1) (j.val+1) (by omega) j.isLt
    have D := chart i.val j.val hlt.le j.isLt.le
    have H := rectangle (f i.val) (f (i.val+1)) (f j.val) (f (j.val+1))
    change 2 * inner ℝ (v i) (v j) = _ at H
    push_cast at A B C D
    have hj : (j.val : ℝ) ≤ (n : ℝ) := by exact_mod_cast j.isLt.le
    have hi : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
    have cap := mul_le_mul_of_nonneg_left
      (show (j.val : ℝ) - (i.val : ℝ) ≤ (n : ℝ) by linarith) hδ
    apply abs_le.mpr
    constructor <;> nlinarith only [H, A.1, A.2, B.1, B.2, C.1, C.2, D.1, D.2, cap]
  have off (i j : Fin n) (hne : j ≠ i) :
      (inner ℝ (v i) (v j))^2 ≤ (δ*(n : ℝ))^2 := by
    have H : |inner ℝ (v i) (v j)| ≤ δ*(n : ℝ) := by
      rcases lt_or_gt_of_ne hne with h | h
      · rw [real_inner_comm]
        exact cross j i h
      · exact cross i j h
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) H 2
  have row (i : Fin n) :
      (∑ j, (inner ℝ (v i) (v j))^2) ≤ (1+δ)^2 + (n : ℝ)*(δ*n)^2 := by
    calc
      _ ≤ ∑ j : Fin n, ((if j = i then (1+δ)^2 else 0) + (δ*(n : ℝ))^2) := by
        apply Finset.sum_le_sum
        intro j _
        by_cases e : j = i
        · subst j
          rw [if_pos rfl, real_inner_self_eq_norm_sq]
          exact (pow_le_pow_left₀ (sq_nonneg _) (edge i).2 2).trans
            (le_add_of_nonneg_right (sq_nonneg _))
        · rw [if_neg e, zero_add]
          exact off i j e
      _ = _ := by simp [Finset.sum_add_distrib, nsmul_eq_mul]
  have low : (n : ℝ) ≤ ∑ i, ‖v i‖^2 := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => (edge i).1)
  have high : (∑ i, ∑ j, (inner ℝ (v i) (v j))^2) ≤
      (n : ℝ)*((1+δ)^2 + (n : ℝ)*(δ*n)^2) := by
    calc
      _ ≤ ∑ _i : Fin n, ((1+δ)^2 + (n : ℝ)*(δ*n)^2) :=
        Finset.sum_le_sum (fun i _ => row i)
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have T := (pow_le_pow_left₀ (Nat.cast_nonneg n : (0 : ℝ) ≤ n) low 2).trans
    ((gramBudget v).trans (mul_le_mul_of_nonneg_left high (Nat.cast_nonneg k)))
  by_cases hn : n = 0
  · subst n
    positivity
  have hp : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  by_contra! H
  nlinarith only [T, mul_pos hp (sub_pos.mpr H)]

private noncomputable def axes : HilbertBasis ℕ ℝ RealL2 :=
  ⟨LinearIsometryEquiv.refl ℝ RealL2⟩

noncomputable def walk : ℕ → RealL2
  | 0 => 0
  | i+1 => walk i + axes i

private theorem past (i j : ℕ) (h : i ≤ j) :
    inner ℝ (walk i) (axes j) = 0 := by
  induction i with
  | zero => simp [walk]
  | succ i ih =>
    have hn : i ≠ j := by omega
    have ort : inner ℝ (axes i) (axes j) = 0 := axes.orthonormal.2 hn
    change inner ℝ (walk i + axes i) (axes j) = 0
    rw [inner_add_left, ih (by omega), ort, add_zero]

theorem walk_forward (i j : ℕ) (h : i ≤ j) :
    dist (walk i) (walk j)^2 = (j : ℝ) - i := by
  induction j with
  | zero =>
    have he : i = 0 := by omega
    subst i
    simp
  | succ j ih =>
    by_cases hij : i ≤ j
    · have ort : inner ℝ (walk j - walk i) (axes j) = 0 := by
        rw [inner_sub_left, past j j le_rfl, past i j hij, sub_zero]
      have symmOrt : inner ℝ (axes j) (walk j - walk i) = 0 := by
        rw [real_inner_comm, ort]
      have old := ih hij
      rw [dist_comm (walk i) (walk j), dist_eq_norm] at old
      have step : walk (j+1) - walk i = (walk j - walk i) + axes j := by
        change walk j + axes j - walk i = _
        abel
      calc
        _ = ‖(walk j - walk i) + axes j‖^2 := by
          rw [dist_comm, dist_eq_norm, step]
        _ = ‖walk j - walk i‖^2 + ‖axes j‖^2 := by
          simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
            ort, symmOrt, add_zero, zero_add]
        _ = _ := by rw [old, axes.orthonormal.1 j, Nat.cast_succ]; ring
    · have he : i = j+1 := by omega
      subst i
      simp

private theorem binAux (w h : ℝ) (hw : 0 ≤ w) (m : ℕ) :
    w < (m : ℝ)*h →
      ∃ t : Fin m, (t.val : ℝ)*h ≤ w ∧ w < ((t.val : ℝ)+1)*h := by
  induction m with
  | zero =>
    intro H
    have H' : w < 0 := by simpa using H
    exact (not_lt_of_ge hw H').elim
  | succ m ih =>
    intro H
    by_cases L : w < (m : ℝ)*h
    · obtain ⟨t, ht, ht'⟩ := ih L
      exact ⟨⟨t.val, Nat.lt_succ_of_lt t.isLt⟩, ht, ht'⟩
    · exact ⟨⟨m, Nat.lt_succ_self m⟩, le_of_not_gt L, by simpa only [Nat.cast_succ] using H⟩

private theorem squared_line_doubling {S : Set RealL2} (u : S → ℝ)
    (hu : ∀ y z : S, dist y z ^ 2 = |u y - u z|) : DoublingAtMost S 8 := by
  classical
  intro x r hr
  let cell (t : Fin 8) (y : S) : Prop :=
    (t.val : ℝ)*(r^2/4) ≤ u y - u x + r^2 ∧
      u y - u x + r^2 < ((t.val : ℝ)+1)*(r^2/4)
  have cover (y : S) (hy : dist y x < r) : ∃ t : Fin 8, cell t y := by
    have H := mul_pos (sub_pos.mpr hy) (add_pos_of_pos_of_nonneg hr
      (show 0 ≤ dist y x from dist_nonneg))
    have U : |u y - u x| < r^2 := by rw [← hu y x]; nlinarith only [H]
    obtain ⟨L, R⟩ := abs_lt.mp U
    exact binAux (u y - u x + r^2) (r^2/4) (by linarith only [L]) 8
      (by norm_num <;> linarith only [R])
  have close (t : Fin 8) (y z : S) (hy : cell t y) (hz : cell t z) :
      dist y z < r/2 := by
    obtain ⟨A, B⟩ := hy
    obtain ⟨C, D⟩ := hz
    have gap : |u y - u z| < r^2/4 := by
      apply abs_lt.mpr
      constructor <;> nlinarith only [A, B, C, D]
    rw [← hu y z] at gap
    by_contra! H
    have T := mul_nonneg (sub_nonneg.mpr H)
      (show 0 ≤ dist y z + r/2 from add_nonneg dist_nonneg (by positivity))
    nlinarith only [T, gap]
  let c (t : Fin 8) : S := if H : ∃ y, cell t y then H.choose else x
  have good (t : Fin 8) (H : ∃ y, cell t y) : cell t (c t) := by
    simpa only [c, dif_pos H] using H.choose_spec
  refine ⟨Finset.univ.image c, ?_, ?_⟩
  · calc
      _ ≤ (Finset.univ : Finset (Fin 8)).card := Finset.card_image_le
      _ = 8 := by simp
  · intro y hy
    obtain ⟨t, ht⟩ := cover y hy
    exact ⟨c t, Finset.mem_image_of_mem c (Finset.mem_univ t),
      close t y (c t) ht (good t ⟨y, ht⟩)⟩

-- The same explicit 8-doubling set obstructs arbitrarily accurate charts
-- in each fixed dimension. The bound does not exclude arbitrary distortion.
theorem explicit_walk_obstruction :
    DoublingAtMost (Set.range walk) 8 ∧
      ∀ (k : ℕ) (δ : ℝ), 0 ≤ δ →
        ∀ f : Set.range walk → EuclideanSpace ℝ (Fin k),
          (∀ x y, dist x y ^ 2 ≤ dist (f x) (f y)^2 ∧
            dist (f x) (f y)^2 ≤ (1+δ)*dist x y ^ 2) →
          ∀ n : ℕ, (n : ℝ) ≤ (k : ℝ)*((1+δ)^2 + (n : ℝ)^3*δ^2) := by
  classical
  constructor
  · have pre (x : Set.range walk) : ∃ i, walk i = x.val := x.property
    choose idx hidx using pre
    apply squared_line_doubling (fun x => (idx x : ℝ))
    intro x y
    change dist x.val y.val ^ 2 = |(idx x : ℝ) - (idx y : ℝ)|
    calc
      _ = dist (walk (idx x)) (walk (idx y))^2 := by rw [hidx x, hidx y]
      _ = _ := by
        rcases le_total (idx x) (idx y) with h | h
        · rw [walk_forward _ _ h, abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h))]
          ring
        · rw [dist_comm, walk_forward _ _ h, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
  · intro k δ hδ f hf n
    let pt (i : ℕ) : Set.range walk := ⟨walk i, ⟨i, rfl⟩⟩
    apply orthogonal_walk_dimension δ hδ (fun i => f (pt i))
    intro i j hij _
    have hs : dist (pt i) (pt j)^2 = (j : ℝ) - i := walk_forward i j hij
    simpa only [hs] using hf (pt i) (pt j)

end OrthogonalWalk
```
