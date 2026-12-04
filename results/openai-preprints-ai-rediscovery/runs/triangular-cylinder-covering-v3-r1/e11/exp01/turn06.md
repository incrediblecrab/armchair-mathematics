```lean
private theorem sweep_face_time {ι : Type*} [Fintype ι]
    (s v b : ι → ℝ) (hs : ∀ i, s i ≤ b i) (hv : ∃ i, 0 < v i) :
    ∃ t : ℝ, 0 ≤ t ∧ (∀ i, s i + t * v i ≤ b i) ∧
      ∃ i, 0 < v i ∧ s i + t * v i = b i := by
  classical
  let S := Finset.univ.filter (fun i => 0 < v i)
  let price := fun i => (b i - s i) / v i
  obtain ⟨i, hi⟩ := hv
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image S price
    (show S.Nonempty from ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩)
  have hjv : 0 < v j := (Finset.mem_filter.mp hj).2
  have ht : 0 ≤ price j := div_nonneg (sub_nonneg.mpr (hs j)) hjv.le
  refine ⟨price j, ht, ?_, j, hjv, ?_⟩
  · intro k
    by_cases hk : 0 < v k
    · have h := (le_div_iff₀ hk).mp
          (hmin k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩))
      linarith only [h]
    · linarith only [hs k, mul_nonpos_of_nonneg_of_nonpos ht (le_of_not_gt hk)]
  · dsimp [price]
    rw [div_mul_cancel₀ _ hjv.ne']
    ring

def sweepOctagon (A B g h S T : ℝ) : Prop :=
  (∀ i : ℝ, i^2 = 1 → i*S ≤ A) ∧
  (∀ j : ℝ, j^2 = 1 → j*T ≤ B) ∧
  ∀ i j : ℝ, i^2 = 1 → j^2 = 1 →
    i*B*S+j*A*T ≤ A*B+i*j*g+h

theorem sweep_octagon_exit (A B g h S T X Y : ℝ)
    (hin : sweepOctagon A B g h S T) (hn : X ≠ 0 ∨ Y ≠ 0) :
    ∃ t : ℝ, 0 ≤ t ∧ sweepOctagon A B g h (S+t*X) (T+t*Y) ∧
      ((∃ i : ℝ, i^2=1 ∧ 0 < i*X ∧ i*(S+t*X)=A) ∨
       (∃ j : ℝ, j^2=1 ∧ 0 < j*Y ∧ j*(T+t*Y)=B) ∨
       ∃ i j : ℝ, i^2=1 ∧ j^2=1 ∧
         i*B*(S+t*X)+j*A*(T+t*Y)=A*B+i*j*g+h) := by
  let s : Bool → ℝ := fun z => if z then 1 else -1
  have hs (z) : (s z)^2=1 := by cases z <;> norm_num [s]
  have hrep (i : ℝ) (hi : i^2=1) : ∃ z, s z=i := by
    rcases (mul_eq_zero.mp (show (i-1)*(i+1)=0 by nlinarith only [hi])) with h|h
    · exact ⟨true,by dsimp [s]; linarith⟩
    · exact ⟨false,by dsimp [s]; linarith⟩
  let I := (Bool ⊕ Bool) ⊕ (Bool × Bool)
  let row : I → ℝ → ℝ → ℝ
    | .inl (.inl i), a, _ => s i*a
    | .inl (.inr j), _, b => s j*b
    | .inr (i,j), a, b => s i*B*a+s j*A*b
  let cap : I → ℝ
    | .inl (.inl _i) => A
    | .inl (.inr _j) => B
    | .inr (i,j) => A*B+s i*s j*g+h
  have allrows (a b : ℝ) :
      sweepOctagon A B g h a b ↔ ∀ k, row k a b ≤ cap k := by
    constructor
    · intro H k
      rcases k with (i|j)|⟨i,j⟩
      · exact H.1 (s i) (hs i)
      · exact H.2.1 (s j) (hs j)
      · exact H.2.2 (s i) (s j) (hs i) (hs j)
    · intro H
      refine ⟨?_,?_,?_⟩
      · intro i hi
        obtain ⟨z,rfl⟩ := hrep i hi
        exact H (.inl (.inl z))
      · intro j hj
        obtain ⟨z,rfl⟩ := hrep j hj
        exact H (.inl (.inr z))
      · intro i j hi hj
        obtain ⟨z,rfl⟩ := hrep i hi
        obtain ⟨w,rfl⟩ := hrep j hj
        exact H (.inr (z,w))
  have hpos (v : ℝ) (hv : v ≠ 0) : ∃ z, 0 < s z*v := by
    rcases lt_or_gt_of_ne hv with h|h
    · exact ⟨false,by simpa [s] using neg_pos.mpr h⟩
    · exact ⟨true,by simpa [s] using h⟩
  have hv : ∃ k, 0 < row k X Y := by
    rcases hn with h|h
    · obtain ⟨z,hz⟩ := hpos X h
      exact ⟨.inl (.inl z),hz⟩
    · obtain ⟨z,hz⟩ := hpos Y h
      exact ⟨.inl (.inr z),hz⟩
  obtain ⟨t,ht,H,k,hv',he⟩ := sweep_face_time (fun k => row k S T)
    (fun k => row k X Y) cap ((allrows S T).mp hin) hv
  have lin (k) : row k (S+t*X) (T+t*Y) = row k S T+t*row k X Y := by
    rcases k with (i|j)|⟨i,j⟩ <;> dsimp only [row] <;> ring
  refine ⟨t,ht,(allrows _ _).mpr (fun l => (lin l).trans_le (H l)),?_⟩
  have hit := (lin k).trans he
  rcases k with (i|j)|⟨i,j⟩
  · exact Or.inl ⟨s i,hs i,hv',hit⟩
  · exact Or.inr (Or.inl ⟨s j,hs j,hv',hit⟩)
  · exact Or.inr (Or.inr ⟨s i,s j,hs i,hs j,hit⟩)
```
