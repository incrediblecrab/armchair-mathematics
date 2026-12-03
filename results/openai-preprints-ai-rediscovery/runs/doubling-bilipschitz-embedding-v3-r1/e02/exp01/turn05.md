```lean
namespace ClusterFold

private theorem sparse_weights (N m : ℕ) (hm : 0 < m) :
    ((4 : ℝ)^m - 1) *
      (∑ j ∈ (Finset.range N).filter (fun j => m ∣ j+1), (1/4 : ℝ)^(j+1)) ≤ 1 := by
  let e (k : ℕ) := m*(k+1)-1
  let q := (1/4 : ℝ)^m
  have em (k : ℕ) : e k + 1 = m*(k+1) :=
    Nat.sub_add_cancel (Nat.mul_pos hm (Nat.succ_pos k))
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
  have hpre : (∑ i ∈ Finset.range t, v i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp [v, pre i (Finset.mem_range.mp hi)]
  have hsplit : (∑ i ∈ Finset.range n, v i) = v t + T := by
    have h := Finset.sum_range_add v (t+1) N
    rw [he, Finset.sum_range_succ, hpre, zero_add] at h
    exact h
  have total : ‖T‖ ≤ 2*D*R * (∑ j ∈ Finset.range N, (1/4 : ℝ)^(j+1)) := calc
    ‖T‖ ≤ ∑ j ∈ Finset.range N, ‖v (t+1+j)‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range N, 2*D*R*(1/4 : ℝ)^(j+1) :=
      Finset.sum_le_sum (fun j _ => (B.put_le _ _).trans (tail j))
    _ = _ := by rw [Finset.mul_sum]
  have wAll : 3 * (∑ j ∈ Finset.range N, (1/4 : ℝ)^(j+1)) ≤ 1 := by
    have h := sparse_weights N 1 (by decide)
    rw [show (4 : ℝ)^1-1 = 3 by norm_num] at h
    simpa using h
  have total' : ‖T‖ ≤ 2*D*R/3 := by
    linarith only [total, mul_le_mul_of_nonneg_left wAll (show 0 ≤ 2*D*R by positivity)]
  have hproj : B.get t T = ∑ j ∈ I, B.get t (v (t+1+j)) := by
    dsimp only [T, I]
    rw [map_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : m ∣ j+1
    · rw [if_pos h]
    · rw [if_neg h]
      exact B.off t j _ h
  have sparse : ‖B.get t T‖ ≤ 2*D*R * (∑ j ∈ I, (1/4 : ℝ)^(j+1)) := calc
    _ ≤ ∑ j ∈ I, ‖B.get t (v (t+1+j))‖ := by rw [hproj]; exact norm_sum_le _ _
    _ ≤ ∑ j ∈ I, 2*D*R*(1/4 : ℝ)^(j+1) :=
      Finset.sum_le_sum (fun j _ => (B.get_le _ _).trans ((B.put_le _ _).trans (tail j)))
    _ = _ := by rw [Finset.mul_sum]
  have wge : 0 ≤ ∑ j ∈ I, (1/4 : ℝ)^(j+1) := by positivity
  have wSparse : (4*D) * (∑ j ∈ I, (1/4 : ℝ)^(j+1)) ≤ 1 :=
    (mul_le_mul_of_nonneg_right period wge).trans (sparse_weights N m hm)
  have sparse' : ‖B.get t T‖ ≤ R/2 := by
    linarith only [sparse, mul_le_mul_of_nonneg_right wSparse hR]
  have cancel : B.get t (v t + T) - B.get t T = g t := by
    simp [v, B.diag]
  have back := norm_sub_le (B.get t (v t + T)) (B.get t T)
  rw [cancel] at back
  change R/2 ≤ ‖∑ i ∈ Finset.range n, v i‖ ∧ ‖∑ i ∈ Finset.range n, v i‖ ≤ _
  rw [hsplit]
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
  obtain ⟨L, U⟩ := fold_estimate hm ht B hD hR period g
    (fun i hi => by simp [g, agree i hi]) (by simpa [g, dist_eq_norm] using A)
    (by simpa [g, dist_eq_norm] using C) (fun j => by simpa [g, dist_eq_norm] using tail j)
  have eqdist : ‖∑ i ∈ Finset.range S.card, B.tag i (g i)‖ = dist (F x) (F y) := by
    simp only [g, F, dist_eq_norm, map_sub, Finset.sum_sub_distrib]
  rw [eqdist] at L U
  constructor
  · linarith
  · linarith only [U, mul_le_mul_of_nonneg_left low hD]

private theorem eucl_norm {I : Type*} [Fintype I] (z : EuclideanSpace ℝ I) :
    ‖z‖ = Real.sqrt (∑ i, ‖z i‖ ^ 2) := by
  first | exact EuclideanSpace.norm_eq z | exact PiLp.norm_eq_of_L2 z | exact?

noncomputable def euclideanBlocks {m : ℕ} (hm : 0 < m) (k : ℕ) :
    Blocks m (EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin m × Fin k)) := by
  classical
  let row (i : ℕ) : Fin m := ⟨i%m, Nat.mod_lt _ hm⟩
  let ins (i : ℕ) : EuclideanSpace ℝ (Fin k) →+ EuclideanSpace ℝ (Fin m × Fin k) :=
    { toFun := fun z => WithLp.toLp 2 (fun v => if v.1 = row i then z v.2 else 0)
      map_zero' := by
        ext v
        change (if v.1 = row i then (0 : ℝ) else 0) = 0
        simp
      map_add' := by
        intro z w
        ext v
        change (if v.1 = row i then z v.2 + w v.2 else 0) =
          (if v.1 = row i then z v.2 else 0) + (if v.1 = row i then w v.2 else 0)
        by_cases h : v.1 = row i <;> simp [h] }
  let readRow (i : ℕ) : EuclideanSpace ℝ (Fin m × Fin k) →+ EuclideanSpace ℝ (Fin k) :=
    { toFun := fun z => WithLp.toLp 2 (fun a => z (row i, a))
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have bad (i j : ℕ) (h : ¬ m ∣ j+1) : row i ≠ row (i+1+j) := by
    intro he
    have hh : i%m = (i+1+j)%m := congrArg Fin.val he
    have a := Nat.mod_add_div i m
    have b := Nat.mod_add_div (i+1+j) m
    apply h
    refine ⟨(i+1+j)/m - i/m, ?_⟩
    rw [Nat.mul_sub]
    omega
  refine ⟨ins, readRow, ?_, ?_, ?_, ?_⟩
  · intro i z
    rw [eucl_norm, eucl_norm]
    apply Real.sqrt_le_sqrt
    change (∑ v : Fin m × Fin k, ‖if v.1 = row i then z v.2 else 0‖^2) ≤
      ∑ j : Fin k, ‖z j‖^2
    rw [Fintype.sum_prod_type]
    apply le_of_eq
    calc
      _ = ∑ u : Fin m, (if u = row i then ∑ j : Fin k, ‖z j‖^2 else 0) := by
        apply Finset.sum_congr rfl
        intro u _
        by_cases h : u = row i <;> simp [h]
      _ = _ := by simp
  · intro i z
    rw [eucl_norm, eucl_norm]
    apply Real.sqrt_le_sqrt
    change (∑ j : Fin k, ‖z (row i,j)‖^2) ≤ ∑ v : Fin m × Fin k, ‖z v‖^2
    rw [Fintype.sum_prod_type]
    exact Finset.single_le_sum (f := fun u : Fin m => ∑ j : Fin k, ‖z (u,j)‖^2)
      (fun u _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Finset.mem_univ (row i))
  · intro i z
    ext a
    change (if row i = row i then z a else 0) = z a
    simp
  · intro i j z h
    ext a
    change (if row i = row (i+1+j) then z a else 0) = 0
    simp [bad i j h]

private def reindex {I J : Type*} (e : I ≃ J) (z : EuclideanSpace ℝ I) :
    EuclideanSpace ℝ J := WithLp.toLp 2 (fun j => z (e.symm j))

private theorem reindex_dist {I J : Type*} [Fintype I] [Fintype J] (e : I ≃ J)
    (x y : EuclideanSpace ℝ I) : dist (reindex e x) (reindex e y) = dist x y := by
  simp only [dist_eq_norm, eucl_norm]
  congr 1
  change (∑ j : J, ‖x (e.symm j) - y (e.symm j)‖^2) = ∑ i : I, ‖x i - y i‖^2
  exact e.symm.sum_comp (fun i => ‖x i - y i‖^2)

theorem fold_euclidean {X : Type*} [MetricSpace X] {m k : ℕ} (hm : 0 < m)
    (S : Finset X) {D : ℝ} (hD : 0 ≤ D) (period : 4*D ≤ (4 : ℝ)^m-1)
    (f : ℕ → X → EuclideanSpace ℝ (Fin k))
    (splits : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      ∃ t < S.card, ∃ R : ℝ,
        R/2 ≤ dist x y ∧ dist x y ≤ 3*R/2 ∧
        (∀ i < t, f i x = f i y) ∧
        R ≤ dist (f t x) (f t y) ∧ dist (f t x) (f t y) ≤ D*R ∧
        ∀ j : ℕ, dist (f (t+1+j) x) (f (t+1+j) y) ≤ 2*D*R*(1/4 : ℝ)^(j+1)) :
    ∃ F : X → EuclideanSpace ℝ (Fin (m*k)), ∀ x ∈ S, ∀ y ∈ S,
      dist x y / 3 ≤ dist (F x) (F y) ∧ dist (F x) (F y) ≤ (10*D/3)*dist x y := by
  obtain ⟨F, hF⟩ := fold_map hm (euclideanBlocks hm k) S hD period f splits
  let e : Fin m × Fin k ≃ Fin (m*k) := finProdFinEquiv
  refine ⟨fun x => reindex e (F x), ?_⟩
  intro x hx y hy
  simpa only [reindex_dist] using hF x hx y hy

end ClusterFold
```
