```lean
namespace SparsePeel

noncomputable def live {I : Type*} [Fintype I] (v : I → ℝ) : Finset I := by
  classical
  exact Finset.univ.filter fun i => v i ≠ 0

@[simp] theorem mem_live {I : Type*} [Fintype I] {v : I → ℝ} {i : I} :
    i ∈ live v ↔ v i ≠ 0 := by
  classical
  simp [live]

private theorem at_fin_sum (A : Finset ℕ) (g : ℕ → RealL2) (j : ℕ) :
    (∑ i ∈ A, g i : RealL2) j = ∑ i ∈ A, (g i) j := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i A hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    change (g i) j + (∑ n ∈ A, g n : RealL2) j = _
    rw [ih]

private theorem finite_single_expansion (z : RealL2) (A : Finset ℕ)
    (hz : ∀ i ∉ A, z i = 0) :
    z = ∑ i ∈ A, (lp.single 2 i (z i) : RealL2) := by
  classical
  apply Subtype.ext
  funext j
  change z j = (∑ i ∈ A, (lp.single 2 i (z i) : RealL2)) j
  rw [at_fin_sum]
  simp only [lp.single_apply]
  by_cases hj : j ∈ A
  · rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hne
      simp [Pi.single_eq_of_ne (Ne.symm hne)]
    · exact fun h => (h hj).elim
  · rw [hz j hj]
    symm
    apply Finset.sum_eq_zero
    intro i hi
    have hne : j ≠ i := fun e => hj (e ▸ hi)
    simp [Pi.single_eq_of_ne hne]

private theorem coord_le_dist (x y : RealL2) (j : ℕ) : |x j - y j| ≤ dist x y := by
  rw [dist_eq_norm, ← Real.norm_eq_abs]
  exact lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) (x-y) j

theorem sparse_finite_coordinates {S : Set RealL2} [Fintype S] (s : ℕ)
    (sparse : ∀ x : S, ∃ A : Finset ℕ, A.card ≤ s ∧ ∀ i ∉ A, (x : RealL2) i = 0) :
    ∃ W : Finset ℕ, ∃ v : S → (W → ℝ),
      (∀ x, (live (v x)).card ≤ s) ∧
      (∀ x y, dist (v x) (v y) ≤ dist x y) ∧
      ∀ x y, dist x y ≤ (2*(s : ℝ)+1) * dist (v x) (v y) := by
  classical
  choose A hA hout using sparse
  let W := Finset.univ.biUnion A
  have sub (x : S) : A x ⊆ W :=
    fun i hi => Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _, hi⟩
  let v (x : S) (i : W) := (x : RealL2) i.val
  refine ⟨W, v, ?_, ?_, ?_⟩
  · intro x
    have inA (i : live (v x)) : i.val.val ∈ A x := by
      by_contra h
      exact (mem_live.mp i.property) (hout x i.val.val h)
    let f (i : live (v x)) : A x := ⟨i.val.val, inA i⟩
    have inj : Function.Injective f := by
      intro i j h
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun k : A x => (k : ℕ)) h
    have hc := Fintype.card_le_of_injective f inj
    simp only [Fintype.card_coe] at hc
    exact hc.trans (hA x)
  · intro x y
    apply (dist_pi_le_iff dist_nonneg).mpr
    intro j
    exact coord_le_dist x.val y.val j.val
  · intro x y
    let U := A x ∪ A y
    let z : RealL2 := x.val - y.val
    have hz (i : ℕ) (hi : i ∉ U) : z i = 0 := by
      have hx : i ∉ A x := fun h => hi (Finset.mem_union.mpr (Or.inl h))
      have hy : i ∉ A y := fun h => hi (Finset.mem_union.mpr (Or.inr h))
      change x.val i - y.val i = 0
      rw [hout x i hx, hout y i hy, sub_self]
    have hU : U ⊆ W := Finset.union_subset (sub x) (sub y)
    have bound (i : ℕ) (hi : i ∈ U) : ‖z i‖ ≤ dist (v x) (v y) := by
      exact (dist_pi_le_iff (dist_nonneg : 0 ≤ dist (v x) (v y))).mp le_rfl ⟨i, hU hi⟩
    have hcard : U.card ≤ 2*s := (Finset.card_union_le ..).trans (by
      have hx := hA x
      have hy := hA y
      omega)
    have hc : (U.card : ℝ) ≤ 2*(s : ℝ) := by exact_mod_cast hcard
    calc
      dist x y = ‖z‖ := dist_eq_norm x.val y.val
      _ = ‖∑ i ∈ U, (lp.single 2 i (z i) : RealL2)‖ :=
        congrArg (fun w : RealL2 => ‖w‖) (finite_single_expansion z U hz)
      _ ≤ ∑ i ∈ U, ‖(lp.single 2 i (z i) : RealL2)‖ := norm_sum_le ..
      _ ≤ ∑ _i ∈ U, dist (v x) (v y) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [lp.norm_single (by norm_num : (0 : ENNReal) < 2)]
        exact bound i hi
      _ = (U.card : ℝ) * dist (v x) (v y) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hc]) dist_nonneg

theorem sparse_finite_model {S : Set RealL2} [Fintype S] (s : ℕ)
    (sparse : ∀ x : S, ∃ A : Finset ℕ, A.card ≤ s ∧ ∀ i ∉ A, (x : RealL2) i = 0) :
    ∃ W : Finset ℕ, ∃ T : Finset (ℝ × (W → ℝ)), ∃ q : S → T,
      Function.Surjective q ∧ (∀ z : T, (live z.val.2).card ≤ s) ∧
      (∀ x y, dist (q x) (q y) ≤ dist x y) ∧
      ∀ x y, dist x y ≤ (2*(s : ℝ)+1) * dist (q x) (q y) := by
  classical
  obtain ⟨W, v, hs, hu, hl⟩ := sparse_finite_coordinates s sparse
  let e (x : S) : ℝ × (W → ℝ) := (0, v x)
  let T := Finset.univ.image e
  let q (x : S) : T := ⟨e x, Finset.mem_image_of_mem e (Finset.mem_univ x)⟩
  have onto : Function.Surjective q := by
    intro z
    obtain ⟨x, _, he⟩ := Finset.mem_image.mp z.property
    exact ⟨x, Subtype.ext he⟩
  have same (x y : S) : dist (q x) (q y) = dist (v x) (v y) := by
    change max (dist (0 : ℝ) 0) (dist (v x) (v y)) = _
    rw [dist_self, max_eq_right dist_nonneg]
  refine ⟨W, T, q, onto, ?_, ?_, ?_⟩
  · intro z
    obtain ⟨x, rfl⟩ := onto z
    exact hs x
  · intro x y
    rw [same]
    exact hu x y
  · intro x y
    rw [same]
    exact hl x y

end SparsePeel
```
