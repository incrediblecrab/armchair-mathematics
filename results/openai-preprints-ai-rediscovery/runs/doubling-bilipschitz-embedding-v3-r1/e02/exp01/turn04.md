```lean
namespace ClusterFold

private theorem sparse_weights (N m : ℕ) (hm : 0 < m) :
    ((4 : ℝ)^m - 1) *
      (∑ j ∈ (Finset.range N).filter (fun j => m ∣ j+1), (1/4 : ℝ)^(j+1)) ≤ 1 := by
  let e (k : ℕ) := m*(k+1)-1
  let q := (1/4 : ℝ)^m
  have em (k : ℕ) : e k + 1 = m*(k+1) := by
    have hp := Nat.mul_pos hm (Nat.succ_pos k)
    dsimp [e]
    omega
  have inj : Function.Injective e := by
    intro a b hab
    have H : m*(a+1) = m*(b+1) := by rw [← em a, ← em b, hab]
    have hh : a+1 = b+1 := Nat.eq_of_mul_eq_mul_left hm H
    omega
  have incl : (Finset.range N).filter (fun j => m ∣ j+1) ⊆ (Finset.range N).image e := by
    intro i hi
    obtain ⟨hin, w, hw⟩ := Finset.mem_filter.mp hi
    have hiN := Finset.mem_range.mp hin
    cases w with
    | zero => simp at hw
    | succ w =>
      have hl := Nat.mul_le_mul_right (w+1) (show 1 ≤ m from hm)
      simp only [Nat.one_mul] at hl
      have he := em w
      exact Finset.mem_image.mpr ⟨w, Finset.mem_range.mpr (by omega), by omega⟩
  have bound :
      (∑ j ∈ (Finset.range N).filter (fun j => m ∣ j+1), (1/4 : ℝ)^(j+1)) ≤
      ∑ k ∈ Finset.range N, q^(k+1) := calc
    _ ≤ ∑ j ∈ (Finset.range N).image e, (1/4 : ℝ)^(j+1) :=
      Finset.sum_le_sum_of_subset_of_nonneg incl (by intros; positivity)
    _ = _ := by
      rw [Finset.sum_image (fun _ _ _ _ h => inj h)]
      apply Finset.sum_congr rfl
      intro k _
      rw [em, pow_mul]
  have inv : (4 : ℝ)^m * q = 1 := by
    dsimp [q]
    rw [← mul_pow]
    norm_num
  have budget (n : ℕ) :
      ((4 : ℝ)^m-1) * (∑ k ∈ Finset.range n, q^(k+1)) + q^n = 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, pow_succ q n]
      linarith only [ih, congrArg (fun a : ℝ => a*q^n) inv]
  have growth (i : ℕ) : 1 ≤ (4 : ℝ)^i := by
    induction i with
    | zero => norm_num
    | succ i ih => rw [pow_succ]; linarith
  apply (mul_le_mul_of_nonneg_left bound (sub_nonneg.mpr (growth m))).trans
  linarith only [budget N, pow_nonneg (show 0 ≤ q by dsimp [q]; positivity) N]

variable {E H : Type*} [NormedAddCommGroup E] [NormedAddCommGroup H]

structure Blocks (m : ℕ) (E H : Type*) [NormedAddCommGroup E] [NormedAddCommGroup H] where
  tag : ℕ → E →+ H
  get : ℕ → H →+ E
  put_le : ∀ i z, ‖tag i z‖ ≤ ‖z‖
  get_le : ∀ i z, ‖get i z‖ ≤ ‖z‖
  diag : ∀ i z, get i (tag i z) = z
  off : ∀ i j z, (¬ m ∣ j+1) → get i (tag (i+1+j) z) = 0

theorem fold_estimate {m n t : ℕ} (hm : 0 < m) (ht : t < n) (B : Blocks m E H)
    {D R : ℝ} (hD : 0 ≤ D) (hR : 0 ≤ R) (period : 4*D ≤ (4 : ℝ)^m-1)
    (g : ℕ → E) (pre : ∀ i < t, g i = 0)
    (lead₁ : R ≤ ‖g t‖) (lead₂ : ‖g t‖ ≤ D*R)
    (tail : ∀ j : ℕ, ‖g (t+1+j)‖ ≤ 2*D*R*(1/4 : ℝ)^(j+1)) :
    R/2 ≤ ‖∑ i ∈ Finset.range n, B.tag i (g i)‖ ∧
    ‖∑ i ∈ Finset.range n, B.tag i (g i)‖ ≤ 5*D*R/3 := by
  let v (i : ℕ) := B.tag i (g i)
  let N := n-(t+1)
  let T := ∑ j ∈ Finset.range N, v (t+1+j)
  let I := (Finset.range N).filter (fun j => m ∣ j+1)
  have he : t+1+N = n := by dsimp [N]; omega
  have prefix : ∑ i ∈ Finset.range t, v i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp [v, pre i (Finset.mem_range.mp hi)]
  have split : (∑ i ∈ Finset.range n, v i) = v t + T := by
    have h := Finset.sum_range_add v (t+1) N
    rw [he, Finset.sum_range_succ, prefix, zero_add] at h
    exact h
  have total : ‖T‖ ≤ 2*D*R * (∑ j ∈ Finset.range N, (1/4 : ℝ)^(j+1)) := calc
    ‖T‖ ≤ ∑ j ∈ Finset.range N, ‖v (t+1+j)‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range N, 2*D*R*(1/4 : ℝ)^(j+1) :=
      Finset.sum_le_sum (fun j _ => (B.put_le _ _).trans (tail j))
    _ = _ := by rw [Finset.mul_sum]
  have wAll : 3 * (∑ j ∈ Finset.range N, (1/4 : ℝ)^(j+1)) ≤ 1 := by
    simpa using sparse_weights N 1 (by decide)
  have total' : ‖T‖ ≤ 2*D*R/3 := by
    linarith only [total, mul_le_mul_of_nonneg_left wAll (show 0 ≤ 2*D*R by positivity)]
  have proj : B.get t T = ∑ j ∈ I, B.get t (v (t+1+j)) := by
    dsimp only [T, I]
    rw [map_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : m ∣ j+1
    · simp [h]
    · simp [h, v, B.off t j _ h]
  have sparse : ‖B.get t T‖ ≤ 2*D*R * (∑ j ∈ I, (1/4 : ℝ)^(j+1)) := calc
    _ ≤ ∑ j ∈ I, ‖B.get t (v (t+1+j))‖ := by rw [proj]; exact norm_sum_le _ _
    _ ≤ ∑ j ∈ I, 2*D*R*(1/4 : ℝ)^(j+1) :=
      Finset.sum_le_sum (fun j _ => (B.get_le _ _).trans ((B.put_le _ _).trans (tail j)))
    _ = _ := by rw [Finset.mul_sum]
  have wSparse : (4*D) * (∑ j ∈ I, (1/4 : ℝ)^(j+1)) ≤ 1 :=
    (mul_le_mul_of_nonneg_right period (by positivity)).trans (sparse_weights N m hm)
  have sparse' : ‖B.get t T‖ ≤ R/2 := by
    linarith only [sparse, mul_le_mul_of_nonneg_right wSparse hR]
  have cancel : B.get t (v t + T) - B.get t T = g t := by
    simp [v, B.diag]
  have back := norm_sub_le (B.get t (v t + T)) (B.get t T)
  rw [cancel] at back
  change R/2 ≤ ‖∑ i ∈ Finset.range n, v i‖ ∧ _
  rw [show (∑ i ∈ Finset.range n, B.tag i (g i)) = v t + T from split]
  constructor
  · linarith only [back, B.get_le t (v t+T), sparse', lead₁]
  · have front : ‖v t‖ ≤ D*R := (B.put_le _ _).trans lead₂
    linarith only [norm_add_le (v t) T, front, total']

theorem fold_map {X : Type*} [MetricSpace X] {m : ℕ} (hm : 0 < m)
    (B : Blocks m E H) (S : Finset X) {D : ℝ} (hD : 0 ≤ D)
    (period : 4*D ≤ (4 : ℝ)^m-1) (f : ℕ → X → E)
    (splits : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      ∃ t < S.card, ∃ R : ℝ,
        R/2 ≤ dist x y ∧ dist x y ≤ 3*R/2 ∧
        (∀ i < t, f i x = f i y) ∧
        R ≤ dist (f t x) (f t y) ∧ dist (f t x) (f t y) ≤ D*R ∧
        ∀ j : ℕ, dist (f (t+1+j) x) (f (t+1+j) y) ≤ 2*D*R*(1/4 : ℝ)^(j+1)) :
    ∃ F : X → H, ∀ x ∈ S, ∀ y ∈ S,
      dist x y / 3 ≤ dist (F x) (F y) ∧ dist (F x) (F y) ≤ (10*D/3)*dist x y := by
  let F (x : X) := ∑ i ∈ Finset.range S.card, B.tag i (f i x)
  refine ⟨F, ?_⟩
  intro x hx y hy
  by_cases eq : x = y
  · simp [eq]
  obtain ⟨t, ht, R, low, high, agree, A, C, tail⟩ := splits x hx y hy eq
  let g (i : ℕ) := f i x - f i y
  have hR : 0 ≤ R := by linarith [dist_nonneg (x := x) (y := y)]
  have ⟨L, U⟩ := fold_estimate hm ht B hD hR period g
    (fun i hi => by simp [g, agree i hi]) (by simpa [g, dist_eq_norm] using A)
    (by simpa [g, dist_eq_norm] using C) (fun j => by simpa [g, dist_eq_norm] using tail j)
  have eqdist : ‖∑ i ∈ Finset.range S.card, B.tag i (g i)‖ = dist (F x) (F y) := by
    simp only [g, F, dist_eq_norm, map_sub, Finset.sum_sub_distrib]
  rw [eqdist] at L U
  constructor
  · linarith
  · linarith only [U, mul_le_mul_of_nonneg_left low hD]

end ClusterFold
```
