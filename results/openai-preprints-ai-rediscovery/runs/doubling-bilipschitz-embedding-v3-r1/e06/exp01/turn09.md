```lean
namespace SparseGrid

def Band (s target observed : ℝ) : Prop :=
  target ≤ observed ∧ observed ≤ s * target

structure Cell {E : Type*} [PseudoMetricSpace E] (a b c d : E) (s q : ℝ) : Prop where
  ab : Band s (5/4) (dist a b ^ 2)
  ac : Band s (5/4) (dist a c ^ 2)
  bd : Band s (5/4) (dist b d ^ 2)
  cd : Band s (5/4) (dist c d ^ 2)
  ad : Band s (5/2 + 2*q) (dist a d ^ 2)
  bc : Band s (5/2 - 2*q) (dist b c ^ 2)

theorem cell_stability {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a b c d : E} {s q : ℝ} (hs : 1 ≤ s) (hq : 0 ≤ q) (h : Cell a b c d s q) :
    ‖(b-a) - (d-c)‖^2 ≤ 5*(s-1) ∧
      |inner ℝ (b-a) (c-a) - q| ≤ (5/4)*(s-1) := by
  have balance : ‖(b-a) - (d-c)‖^2 =
      dist a b ^ 2 + dist a c ^ 2 + dist b d ^ 2 + dist c d ^ 2 -
      dist a d ^ 2 - dist b c ^ 2 := by
    simp only [dist_eq_norm, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
      real_inner_comm] <;> ring
  have polar : 2*inner ℝ (b-a) (c-a) = dist a b ^ 2 + dist a c ^ 2 - dist b c ^ 2 := by
    simp only [dist_eq_norm, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
      real_inner_comm] <;> ring
  refine ⟨?_, abs_le.mpr ⟨?_, ?_⟩⟩
  · linarith only [balance, h.ab.2, h.ac.2, h.bd.2, h.cd.2, h.ad.1, h.bc.1]
  · nlinarith only [polar, h.ab.1, h.ac.1, h.bc.2, mul_nonneg (sub_nonneg.mpr hs) hq]
  · linarith only [polar, h.ab.2, h.ac.2, h.bc.1]

private theorem cell_exact {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a b c d : E} {q : ℝ} (hq : 0 ≤ q) (h : Cell a b c d 1 q) :
    b-a = d-c ∧ c-a = d-b ∧ inner ℝ (b-a) (c-a) = q := by
  have est := cell_stability le_rfl hq h
  have hz : ‖(b-a) - (d-c)‖^2 = 0 :=
    le_antisymm (by simpa using est.1) (sq_nonneg _)
  have hh : b-a = d-c := by simpa using hz
  have hd : d = (b-a) + c := by simp only [hh, sub_add_cancel]
  have hz' : |inner ℝ (b-a) (c-a) - q| = 0 :=
    le_antisymm (by simpa using est.2) (abs_nonneg _)
  refine ⟨hh, ?_, sub_eq_zero.mp (abs_eq_zero.mp hz')⟩
  rw [hd]
  abel

theorem exact_grid_rank {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (n : ℕ) (F : ℕ → ℕ → E)
    (data : ∀ i j : ℕ, i < n → j < n →
      Cell (F i j) (F (i+1) j) (F i (j+1)) (F (i+1) (j+1)) 1
        (if i = j then 1/4 else 0)) :
    n ≤ Module.finrank ℝ E := by
  classical
  let H (i j : ℕ) := F (i+1) j - F i j
  let V (i j : ℕ) := F i (j+1) - F i j
  have step (i j : ℕ) (hi : i < n) (hj : j < n) :
      H i j = H i (j+1) ∧ V i j = V (i+1) j ∧
        inner ℝ (H i j) (V i j) = if i = j then 1/4 else 0 := by
    apply cell_exact _ (data i j hi hj)
    split <;> norm_num
  have horiz (i : ℕ) (hi : i < n) : ∀ j ≤ n, H i 0 = H i j := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      have h : j < n := by omega
      exact (ih h.le).trans (step i j hi h).1
  have vert (j : ℕ) (hj : j < n) : ∀ i ≤ n, V 0 j = V i j := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      have h : i < n := by omega
      exact (ih h.le).trans (step i j h hj).2.1
  let a (i : Fin n) := H i 0
  let b (j : Fin n) := V 0 j
  have cross (i j : Fin n) : inner ℝ (a i) (b j) = if i = j then 1/4 else 0 := by
    change inner ℝ (H i 0) (V 0 j) = _
    rw [horiz i i.isLt j j.isLt.le, vert j j.isLt i i.isLt.le]
    by_cases he : i = j
    · subst j
      simpa using (step i i i.isLt i.isLt).2.2
    · have hn : i.val ≠ j.val := fun h => he (Fin.ext h)
      simpa only [if_neg he, if_neg hn] using (step i j i.isLt j.isLt).2.2
  have lin : LinearIndependent ℝ a := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    first | intro j | ext j
    have hz : c j * (1/4 : ℝ) = 0 := calc
      _ = ∑ i : Fin n, c i * (if i = j then (1/4 : ℝ) else 0) := by simp [mul_ite]
      _ = inner ℝ (∑ i, c i • a i) (b j) := by
        simp only [sum_inner, real_inner_smul_left, cross]
      _ = 0 := by rw [hc, inner_zero_left]
    linarith only [hz]
  calc
    n = Fintype.card (Fin n) := by simp
    _ ≤ Module.finrank ℝ E := by
      first
      | exact lin.fintype_card_le_finrank
      | exact Fintype.card_le_finrank_of_linearIndependent lin
      | exact?

end SparseGrid
```
