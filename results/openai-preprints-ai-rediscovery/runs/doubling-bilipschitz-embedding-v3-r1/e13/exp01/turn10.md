```lean
namespace BoxPin

noncomputable def interiorAxes {n : ℕ} (w v : Fin n → ℝ) : Finset (Fin n) :=
  Finset.univ.filter (fun i => v i ≠ 0 ∧ v i ≠ w i)

@[simp] theorem mem_interiorAxes {n : ℕ} {w v : Fin n → ℝ} {i : Fin n} :
    i ∈ interiorAxes w v ↔ v i ≠ 0 ∧ v i ≠ w i := by
  simp [interiorAxes]

theorem pin_drops_rank {n j : ℕ} {w v : Fin n → ℝ} {i : Fin n} {t : ℝ}
    (hi : i ∈ interiorAxes w v) (ht : t = 0 ∨ t = w i)
    (hj : (interiorAxes w v).card ≤ j+1) :
    (interiorAxes w (Function.update v i t)).card ≤ j := by
  classical
  have sub : interiorAxes w (Function.update v i t) ⊆ (interiorAxes w v).erase i := by
    intro k hk
    have H := mem_interiorAxes.mp hk
    by_cases he : k = i
    · subst k
      simp only [Function.update_self] at H
      exact (ht.elim H.1 H.2).elim
    · exact Finset.mem_erase.mpr ⟨he, mem_interiorAxes.mpr (by
        simpa only [Function.update_of_ne he] using H)⟩
  have H := Finset.card_le_card sub
  rw [Finset.card_erase_of_mem hi] at H
  omega

variable {X : Type*} [PseudoMetricSpace X] {n : ℕ}

theorem coord_sq_bound (u : X → Fin n → ℝ)
    (chord : ∀ x y, dist x y ^ 2 = ∑ k, (u x k - u y k)^2)
    (x y : X) (i : Fin n) : (u x i - u y i)^2 ≤ dist x y ^ 2 := by
  rw [chord]
  exact Finset.single_le_sum (f := fun k => (u x k - u y k)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem one_pin_sq (u : X → Fin n → ℝ)
    (chord : ∀ x y, dist x y ^ 2 = ∑ k, (u x k - u y k)^2)
    (x z : X) (i : Fin n) (t : ℝ) (hz : u z = Function.update (u x) i t) :
    dist x z ^ 2 = (u x i - t)^2 := by
  classical
  rw [chord, hz, Finset.sum_eq_single i]
  · simp
  · intro k _ hki
    simp [Function.update_of_ne hki]
  · simp

theorem parallel_pin_sq (u : X → Fin n → ℝ)
    (chord : ∀ x y, dist x y ^ 2 = ∑ k, (u x k - u y k)^2)
    (x y p q : X) (i : Fin n) (t : ℝ)
    (hp : u p = Function.update (u x) i t) (hq : u q = Function.update (u y) i t) :
    dist x y ^ 2 = (u x i - u y i)^2 + dist p q ^ 2 := by
  classical
  have H : dist x y ^ 2 = ∑ k,
      ((if k = i then (u x i - u y i)^2 else 0) + (u p k - u q k)^2) := by
    rw [chord]
    apply Finset.sum_congr rfl
    intro k _
    rw [hp, hq]
    by_cases hk : k = i
    · subst k
      simp
    · simp [hk]
  rw [chord p q]
  simpa [Finset.sum_add_distrib] using H

theorem one_pin_local_chart {I : Type*}
    (u : X → Fin n → ℝ) (w : Fin n → ℝ) (j : ℕ)
    (chord : ∀ x y, dist x y ^ 2 = ∑ k, (u x k - u y k)^2)
    (dim : ∀ x, (interiorAxes w (u x)).card ≤ j+1)
    (pins : ∀ x i, i ∈ interiorAxes w (u x) → ∀ t : ℝ, t = 0 ∨ t = w i →
      ∃ z, u z = Function.update (u x) i t)
    (B : I → X → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (lip : ∀ l x y, (interiorAxes w (u x)).card ≤ j →
      (interiorAxes w (u y)).card ≤ j → |B l x - B l y| ≤ dist x y)
    (detect : ∀ x y, (interiorAxes w (u x)).card ≤ j →
      (interiorAxes w (u y)).card ≤ j → ∃ l, dist x y ≤ K*|B l x - B l y|)
    (c : X) (h : ℝ) (hh : 0 < h)
    (lower : ∀ z, (interiorAxes w (u z)).card ≤ j → h ≤ dist c z) :
    ∃ F : Option I → X → ℝ,
      (∀ l x y, dist x c < h → dist y c < h → |F l x - F l y| ≤ dist x y) ∧
      ∀ x y, dist x c < h → dist y c < h →
        ∃ l, dist x y ≤ (K+1)*|F l x - F l y| := by
  classical
  have hc : ¬ (interiorAxes w (u c)).card ≤ j := by
    intro H
    have H' := lower c H
    rw [dist_self] at H'
    exact (not_le_of_gt hh) H'
  obtain ⟨i, hi⟩ := Finset.card_pos.mp
    (show 0 < (interiorAxes w (u c)).card by omega)
  have stays (y : X) (hy : dist y c < h) : i ∈ interiorAxes w (u y) := by
    by_contra hn
    have endpt : u y i = 0 ∨ u y i = w i := by
      by_cases hz : u y i = 0
      · exact Or.inl hz
      · right
        by_contra hw
        exact hn (mem_interiorAxes.mpr ⟨hz, hw⟩)
    obtain ⟨z, hz⟩ := pins c i hi (u y i) endpt
    have rankz : (interiorAxes w (u z)).card ≤ j := by
      rw [hz]
      exact pin_drops_rank hi endpt (dim c)
    have H : dist c z ≤ dist c y :=
      (sq_le_sq₀ dist_nonneg dist_nonneg).mp
        ((one_pin_sq u chord c z i (u y i) hz).le.trans (coord_sq_bound u chord c y i))
    have L := (lower z rankz).trans H
    rw [dist_comm c y] at L
    exact (not_le_of_gt hy) L
  have project (y : X) : ∃ z : X, dist y c < h →
      u z = Function.update (u y) i 0 ∧ (interiorAxes w (u z)).card ≤ j := by
    by_cases hy : dist y c < h
    · obtain ⟨z, hz⟩ := pins y i (stays y hy) 0 (Or.inl rfl)
      refine ⟨z, fun _ => ⟨hz, ?_⟩⟩
      rw [hz]
      exact pin_drops_rank (stays y hy) (Or.inl rfl) (dim y)
    · exact ⟨y, fun H => (hy H).elim⟩
  choose q hq using project
  let F : Option I → X → ℝ
    | none, x => u x i
    | some l, x => B l (q x)
  have splitSq (x y : X) (hx : dist x c < h) (hy : dist y c < h) :
      dist x y ^ 2 = (u x i - u y i)^2 + dist (q x) (q y)^2 :=
    parallel_pin_sq u chord x y (q x) (q y) i 0 (hq x hx).1 (hq y hy).1
  refine ⟨F, ?_, ?_⟩
  · intro l x y hx hy
    cases l with
    | none =>
      change |u x i - u y i| ≤ dist x y
      apply (sq_le_sq₀ (abs_nonneg _) dist_nonneg).mp
      rw [sq_abs]
      exact coord_sq_bound u chord x y i
    | some l =>
      apply (lip l (q x) (q y) (hq x hx).2 (hq y hy).2).trans
      apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
      linarith only [splitSq x y hx hy, sq_nonneg (u x i - u y i)]
  · intro x y hx hy
    obtain ⟨l, hl⟩ := detect (q x) (q y) (hq x hx).2 (hq y hy).2
    have sumBound : dist x y ≤ |u x i - u y i| + dist (q x) (q y) := by
      apply (sq_le_sq₀ dist_nonneg (add_nonneg (abs_nonneg _) dist_nonneg)).mp
      nlinarith only [splitSq x y hx hy, sq_abs (u x i - u y i),
        mul_nonneg (abs_nonneg (u x i - u y i)) (dist_nonneg : 0 ≤ dist (q x) (q y))]
    rcases le_total |u x i - u y i| |B l (q x) - B l (q y)| with H | H
    · refine ⟨some l, ?_⟩
      change dist x y ≤ (K+1)*|B l (q x) - B l (q y)|
      nlinarith only [sumBound, hl, H]
    · refine ⟨none, ?_⟩
      change dist x y ≤ (K+1)*|u x i - u y i|
      nlinarith only [sumBound, hl, mul_le_mul_of_nonneg_left H hK]

-- Intersect the coordinate grid with X itself; no points of the surrounding
-- box are added to X. Thus packing bounds pass to the finite test model.
theorem finite_pin_hull (u : X → Fin n → ℝ) (hu : Function.Injective u)
    (w : Fin n → ℝ)
    (pins : ∀ x i, i ∈ interiorAxes w (u x) → ∀ t : ℝ, t = 0 ∨ t = w i →
      ∃ z, u z = Function.update (u x) i t)
    (A : Finset X) :
    ∃ Y : Set X, Finite Y ∧ (∀ x ∈ A, x ∈ Y) ∧
      ∀ x ∈ Y, ∀ i ∈ interiorAxes w (u x), ∀ t : ℝ, t = 0 ∨ t = w i →
        ∃ z ∈ Y, u z = Function.update (u x) i t := by
  classical
  let B (i : Fin n) : Finset ℝ := insert 0 (insert (w i) (A.image (fun x => u x i)))
  let Y : Set X := {x | ∀ i, u x i ∈ B i}
  let code (x : Y) (i : Fin n) : ↥(B i) := ⟨u x.val i, x.property i⟩
  have hinj : Function.Injective code := by
    intro x y he
    apply Subtype.ext
    apply hu
    funext i
    exact congrArg Subtype.val (congrFun he i)
  refine ⟨Y, Finite.of_injective code hinj, ?_, ?_⟩
  · intro x hx i
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx))
  · intro x hx i hi t ht
    obtain ⟨z, hz⟩ := pins x i hi t ht
    refine ⟨z, ?_, hz⟩
    intro k
    rw [hz]
    by_cases hk : k = i
    · subst k
      rw [Function.update_self]
      rcases ht with he | he <;> simp [he, B]
    · rw [Function.update_of_ne hk]
      exact hx k

end BoxPin
```
