```lean
def wRows {I J : Type} (g : (J → Bool) → Bool) (x : I × J → Bool) : I → Bool :=
  fun i => g (fun j => x (i, j))

def wComp {I J : Type} (f : (I → Bool) → Bool) (g : (J → Bool) → Bool) :
    (I × J → Bool) → Bool :=
  fun x => f (wRows g x)

noncomputable def edgeLoad {I : Type} [Fintype I] (w : Bool → ℝ)
    (f : (I → Bool) → Bool) (x : I → Bool) : ℝ :=
  ∑ i : I, if f (flip x {i}) ≠ f x then w (x i) else 0

theorem edgeLoad_one {I : Type} [Fintype I] (f : (I → Bool) → Bool) (x : I → Bool) :
    edgeLoad (fun _ => 1) f x = (sensitivityAt f x : ℝ) := by
  classical
  unfold edgeLoad
  rw [← Finset.sum_filter]
  simp [sensitivityAt]

theorem wRows_flip {I J : Type} (g : (J → Bool) → Bool) (x : I × J → Bool)
    (i : I) (j : J) :
    wRows g (flip x {(i, j)}) =
      if g (flip (fun b => x (i, b)) {j}) = wRows g x i then wRows g x
      else flip (wRows g x) {i} := by
  classical
  have hr : (fun b => flip x {(i, j)} (i, b)) = flip (fun b => x (i, b)) {j} := by
    funext b
    simp [flip]
  by_cases h : g (flip (fun b => x (i, b)) {j}) = wRows g x i
  · rw [if_pos h]
    funext a
    by_cases ha : a = i
    · subst a
      change g (fun b => flip x {(i, j)} (i, b)) = _
      rwa [hr]
    · simp [wRows, flip, ha]
  · rw [if_neg h]
    funext a
    by_cases ha : a = i
    · subst a
      have hn {v z : Bool} (hz : v ≠ z) : v = !z := by
        cases v <;> cases z <;> simp_all
      change g (fun b => flip x {(i, j)} (i, b)) = _
      rw [hr]
      simpa [flip] using hn h
    · simp [wRows, flip, ha]

theorem edgeLoad_comp {I J : Type} [Fintype I] [Fintype J] (w : Bool → ℝ)
    (f : (I → Bool) → Bool) (g : (J → Bool) → Bool) (x : I × J → Bool) :
    edgeLoad w (wComp f g) x =
      ∑ i : I, if f (flip (wRows g x) {i}) ≠ f (wRows g x)
        then edgeLoad w g (fun j => x (i, j)) else 0 := by
  classical
  have he (i : I) (j : J) :
      (wComp f g (flip x {(i, j)}) ≠ wComp f g x) ↔
        (f (flip (wRows g x) {i}) ≠ f (wRows g x)) ∧
        (g (flip (fun b => x (i, b)) {j}) ≠ wRows g x i) := by
    by_cases h : g (flip (fun b => x (i, b)) {j}) = wRows g x i <;>
      simp [wComp, wRows_flip, h]
  unfold edgeLoad
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : f (flip (wRows g x) {i}) ≠ f (wRows g x)
  · simp only [he, h, true_and, ite_true]
    rfl
  · simp [he, h]

theorem edgeLoad_comp_bound {I J : Type} [Fintype I] [Fintype J]
    (w u v : Bool → ℝ) (f : (I → Bool) → Bool) (g : (J → Bool) → Bool)
    {K L : ℝ} (hK : 0 ≤ K)
    (hg : ∀ y, edgeLoad w g y ≤ K * u (g y))
    (hf : ∀ z, edgeLoad u f z ≤ L * v (f z)) (x : I × J → Bool) :
    edgeLoad w (wComp f g) x ≤ (K * L) * v (wComp f g x) := by
  classical
  let z := wRows g x
  rw [edgeLoad_comp]
  calc
    _ ≤ ∑ i : I, if f (flip z {i}) ≠ f z then K * u (z i) else 0 := by
      refine Finset.sum_le_sum fun i _ => ?_
      change (if f (flip z {i}) ≠ f z then _ else 0) ≤ _
      by_cases h : f (flip z {i}) ≠ f z
      · simp only [if_pos h]
        change edgeLoad w g (fun j => x (i, j)) ≤ K * u (g (fun j => x (i, j)))
        exact hg _
      · simp [h]
    _ = K * edgeLoad u f z := by
      rw [edgeLoad, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp
    _ ≤ K * (L * v (f z)) := mul_le_mul_of_nonneg_left (hf z) hK
    _ = _ := by simp [wComp, z, mul_assoc]

theorem sensitivityAt_wComp_bound {I J : Type} [Fintype I] [Fintype J]
    (u : Bool → ℝ) (f : (I → Bool) → Bool) (g : (J → Bool) → Bool)
    {K L : ℝ} (hK : 0 ≤ K)
    (hg : ∀ y, (sensitivityAt g y : ℝ) ≤ K * u (g y))
    (hf : ∀ z, edgeLoad u f z ≤ L * u (f z)) (x : I × J → Bool) :
    (sensitivityAt (wComp f g) x : ℝ) ≤ (K * L) * u (wComp f g x) := by
  simpa only [edgeLoad_one] using
    edgeLoad_comp_bound (fun _ => 1) u u f g hK
      (fun y => (edgeLoad_one g y).symm ▸ hg y) hf x
```
