```lean
namespace ClusterChart

noncomputable def blockWeight (m j : ℕ) : ℝ :=
  (1 / 8 : ℝ)^j / (1 - (1 / 8 : ℝ)^(m+1))

theorem block_denom_pos (m : ℕ) : 0 < 1 - (1 / 8 : ℝ)^(m+1) := by
  exact sub_pos.mpr (pow_lt_one₀ (by norm_num) (by norm_num) (by omega))

theorem blockWeight_nonneg (m j : ℕ) : 0 ≤ blockWeight m j :=
  div_nonneg (by positivity) (block_denom_pos m).le

theorem blockWeight_wrap (m : ℕ) :
    1 + blockWeight m m / 8 = blockWeight m 0 := by
  have H := (block_denom_pos m).ne'
  unfold blockWeight
  field_simp [H]
  <;> rw [pow_succ (1 / 8 : ℝ) m] <;> ring

theorem blockWeight_next (m j : ℕ) :
    blockWeight m j / 8 = blockWeight m (j+1) := by
  unfold blockWeight
  rw [pow_succ]
  ring

theorem blockWeight_sum (m : ℕ) :
    (∑ j : Fin (m+1), blockWeight m j.val) = 8 / 7 := by
  have geom (n : ℕ) :
      (1 - 1 / 8 : ℝ) * (∑ j : Fin n, (1 / 8 : ℝ)^j.val) = 1 - (1 / 8 : ℝ)^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [mul_add, ih, pow_succ]
      ring
  simp only [blockWeight, ← Finset.sum_div]
  apply (div_eq_iff (block_denom_pos m).ne').mpr
  linarith only [geom (m+1)]

theorem enough_blocks (c : ℝ) (hc : 0 < c) : ∃ m, blockWeight m m ≤ c := by
  have decay (n : ℕ) : (1/8 : ℝ)^n * ((n : ℝ)+1) ≤ 1 := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [pow_succ, Nat.cast_succ]
      have P : 0 ≤ (1/8 : ℝ)^n := by positivity
      nlinarith only [ih, P, mul_nonneg P (Nat.cast_nonneg (α := ℝ) n)]
  obtain ⟨m, hm⟩ := exists_nat_gt (2/c)
  have H := (div_lt_iff₀ hc).mp hm
  have P : 0 ≤ (1/8 : ℝ)^m := by positivity
  have Q : (1/8 : ℝ)^m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have A := mul_le_mul_of_nonneg_left
    (show 2 ≤ ((m : ℝ)+1)*c by linarith) P
  have B := mul_le_mul_of_nonneg_right (decay m) hc.le
  have C := mul_le_mul_of_nonneg_left Q hc.le
  refine ⟨m, (div_le_iff₀ (block_denom_pos m)).mpr ?_⟩
  rw [pow_succ (1/8 : ℝ) m]
  nlinarith only [A, B, C]

variable {V : Type*} [NormedAddCommGroup V]

def rollBlock {m : ℕ} (a : V) (u : Fin (m+1) → V) : Fin (m+1) → V :=
  Fin.cases (a + u (Fin.last m)) (fun j => u j.castSucc)

def blockCost {n : ℕ} (u v : Fin n → V) : ℝ := ∑ j, dist (u j) (v j)

theorem rollBlock_cost {m : ℕ} (a b : V) (u v : Fin (m+1) → V) :
    blockCost (rollBlock a u) (rollBlock b v) ≤ dist a b + blockCost u v := by
  unfold blockCost
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc (fun j => dist (u j) (v j))]
  simp only [rollBlock, Fin.cases_zero, Fin.cases_succ]
  linarith only [dist_add_add_le a (u (Fin.last m)) b (v (Fin.last m))]

theorem rollBlock_keep {m : ℕ} (a : V) (u v : Fin (m+1) → V) (i : Fin (m+1)) :
    ∃ j, dist (rollBlock a u j) (rollBlock a v j) = dist (u i) (v i) := by
  refine Fin.lastCases ?_ (fun t => ?_) i
  · refine ⟨0, ?_⟩
    change dist (a + u _) (a + v _) = _
    simp [dist_eq_norm]
  · exact ⟨t.succ, rfl⟩

theorem rollBlock_envelope {m : ℕ} (a : V) (u : Fin (m+1) → V) {r s : ℝ}
    (ha : ‖a‖ ≤ r) (hs : 8*s ≤ r)
    (hu : ∀ j, ‖u j‖ ≤ blockWeight m j.val * s) :
    ∀ j, ‖rollBlock a u j‖ ≤ blockWeight m j.val * r := by
  have scaled (j : Fin (m+1)) : ‖u j‖ ≤ (blockWeight m j.val / 8) * r := by
    have H := mul_le_mul_of_nonneg_left hs (blockWeight_nonneg m j.val)
    linarith only [H, hu j]
  refine Fin.cases ?_ (fun i => ?_)
  · change ‖a + u (Fin.last m)‖ ≤ blockWeight m 0 * r
    rw [← blockWeight_wrap, add_mul, one_mul]
    exact (norm_add_le ..).trans (add_le_add ha (scaled (Fin.last m)))
  · change ‖u i.castSucc‖ ≤ blockWeight m (i.val+1) * r
    simpa only [Fin.val_castSucc, blockWeight_next] using scaled i.castSucc

theorem blockCost_envelope {m : ℕ} (u v : Fin (m+1) → V) {r s : ℝ}
    (hu : ∀ j, ‖u j‖ ≤ blockWeight m j.val * r)
    (hv : ∀ j, ‖v j‖ ≤ blockWeight m j.val * s) :
    blockCost u v ≤ (8/7 : ℝ) * (r+s) := by
  calc
    _ ≤ ∑ j : Fin (m+1), blockWeight m j.val * (r+s) := by
      apply Finset.sum_le_sum
      intro j _
      rw [mul_add, dist_eq_norm]
      exact (norm_sub_le ..).trans (add_le_add (hu j) (hv j))
    _ = _ := by rw [← Finset.sum_mul, blockWeight_sum]

theorem rollBlock_split {m : ℕ} (a b : V) (u v : Fin (m+1) → V)
    {c d : ℝ} (hd : 0 ≤ d) (hm : blockWeight m m ≤ c)
    (hlo : (3/4 : ℝ)*c*d ≤ dist a b) (hup : dist a b ≤ (5/4 : ℝ)*d)
    (hu : ∀ j, ‖u j‖ ≤ blockWeight m j.val * (d/8))
    (hv : ∀ j, ‖v j‖ ≤ blockWeight m j.val * (d/8)) :
    blockCost (rollBlock a u) (rollBlock b v) ≤ (43/28 : ℝ)*d ∧
      c/2*d ≤ dist (rollBlock a u 0) (rollBlock b v 0) := by
  constructor
  · linarith only [rollBlock_cost a b u v, blockCost_envelope u v hu hv, hup]
  · let i := Fin.last m
    have T := dist_triangle a (a + u i) b
    have S := dist_triangle (a + u i) (b + v i) b
    have A : dist a (a + u i) = ‖u i‖ := by simp [dist_eq_norm, sub_add_eq_sub_sub]
    have B : dist (b + v i) b = ‖v i‖ := by simp [dist_eq_norm]
    have U : ‖u i‖ ≤ blockWeight m m * (d/8) := hu i
    have W : ‖v i‖ ≤ blockWeight m m * (d/8) := hv i
    have H := mul_le_mul_of_nonneg_right hm hd
    change c/2*d ≤ dist (a + u i) (b + v i)
    linarith only [T, S, A, B, U, W, H, hlo]

end ClusterChart
```
