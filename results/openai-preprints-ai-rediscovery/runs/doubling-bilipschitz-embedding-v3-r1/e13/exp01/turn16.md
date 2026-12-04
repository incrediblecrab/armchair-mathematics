```lean
namespace BoxFaceRank

noncomputable abbrev axes {n : ℕ} (w v : Fin n → ℝ) : Finset (Fin n) :=
  Finset.univ.filter (fun i => v i ≠ 0 ∧ v i ≠ w i)

def InBox {n : ℕ} (w v : Fin n → ℝ) : Prop :=
  ∀ i, 0 ≤ v i ∧ v i ≤ w i

def FillsFaces {X : Type*} {n : ℕ} (v : X → Fin n → ℝ) (w : Fin n → ℝ) : Prop :=
  (∀ x, InBox w (v x)) ∧ ∀ x y, InBox w y →
    (∀ i, v x i = 0 ∨ v x i = w i → y i = v x i) → ∃ z, v z = y

theorem fills_of_union {X : Type*} {n : ℕ} (v : X → Fin n → ℝ) (w : Fin n → ℝ)
    (C : Set (Finset (Fin n) × Finset (Fin n)))
    (spec : ∀ y, (∃ x, v x = y) ↔ InBox w y ∧
      ∃ p ∈ C, (∀ i ∈ p.1, y i = 0) ∧ (∀ i ∈ p.2, y i = w i)) :
    FillsFaces v w := by
  refine ⟨fun x => ((spec _).mp ⟨x,rfl⟩).1, ?_⟩
  intro x y hy agree
  obtain ⟨_,p,hp,hz,hw⟩ := (spec _).mp ⟨x,rfl⟩
  exact (spec y).mpr ⟨hy,p,hp,
    fun i hi => (agree i (Or.inl (hz i hi))).trans (hz i hi),
    fun i hi => (agree i (Or.inr (hw i hi))).trans (hw i hi)⟩

theorem move_one {X : Type*} {n : ℕ} {v : X → Fin n → ℝ} {w : Fin n → ℝ}
    (fill : FillsFaces v w) (x : X) (i : Fin n) (hi : i ∈ axes w (v x))
    (t : ℝ) (ht : 0 ≤ t ∧ t ≤ w i) :
    ∃ z, v z = Function.update (v x) i t := by
  classical
  apply fill.2 x
  · intro j
    by_cases hj : j = i
    · subst j
      simpa only [Function.update_self] using ht
    · simpa only [Function.update_of_ne hj] using fill.1 x j
  · intro j he
    have hji : j ≠ i := by
      intro h; subst j
      exact he.elim (Finset.mem_filter.mp hi).2.1 (Finset.mem_filter.mp hi).2.2
    exact Function.update_of_ne hji _ _

theorem endpoint_pin {X : Type*} {n : ℕ} {v : X → Fin n → ℝ} {w : Fin n → ℝ}
    (fill : FillsFaces v w) (x : X) (i : Fin n) (hi : i ∈ axes w (v x))
    (t : ℝ) (ht : t = 0 ∨ t = w i) :
    ∃ z, v z = Function.update (v x) i t := by
  apply move_one fill x i hi
  have hw := (fill.1 x i).1.trans (fill.1 x i).2
  rcases ht with h | h <;> rw [h] <;> exact ⟨by linarith, by linarith⟩

-- Under the actual full-face hypothesis the free-coordinate bound is automatic.
-- Use equal, short displacements even if the entire face has very unequal widths.
theorem rank_le_doubling {S : Set RealL2} {b n : ℕ} (hb : DoublingAtMost S b)
    (v : S → Fin n → ℝ) (w : Fin n → ℝ)
    (chord : ∀ x y, dist x y^2 = ∑ i, (v x i-v y i)^2)
    (fill : FillsFaces v w) (x : S) : (axes w (v x)).card ≤ b := by
  classical
  let A := axes w (v x)
  change A.card ≤ b
  by_cases hn : A.Nonempty
  · obtain ⟨o,ho,hmin⟩ := Finset.exists_min_image A (v x) hn
    let ε := v x o
    have hε : 0 < ε := lt_of_le_of_ne (fill.1 x o).1 (Finset.mem_filter.mp ho).2.1.symm
    have move (i : Fin n) : ∃ z : S, i ∈ A → v z = Function.update (v x) i (v x i-ε) := by
      by_cases hi : i ∈ A
      · obtain ⟨z,hz⟩ := move_one fill x i hi (v x i-ε)
          ⟨sub_nonneg.mpr (hmin i hi), (sub_le_self _ hε.le).trans (fill.1 x i).2⟩
        exact ⟨z,fun _ => hz⟩
      · exact ⟨x, fun h => (hi h).elim⟩
    choose p hp using move
    have near (i : Fin n) (hi : i ∈ A) : dist (p i) x ≤ ε := by
      apply (sq_le_sq₀ dist_nonneg hε.le).mp
      rw [chord, hp i hi, Finset.sum_eq_single i]
      · simp only [Function.update_self]
        nlinarith
      · intro j _ hj
        simp [Function.update_of_ne hj]
      · simp
    have sep (i : Fin n) (hi : i ∈ A) (j : Fin n) (hj : j ∈ A) (hne : i ≠ j) :
        2*(2*ε/3) ≤ dist (p i) (p j) := by
      apply (sq_le_sq₀ (by positivity) dist_nonneg).mp
      rw [chord]
      calc
        _ ≤ 2*ε^2 := by nlinarith only [sq_nonneg ε]
        _ = ∑ k ∈ ({i,j} : Finset (Fin n)), (v (p i) k-v (p j) k)^2 := by
          rw [hp i hi, hp j hj]
          simp [hne,hne.symm] <;> ring
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ => sq_nonneg _)
    have H := prism_pack_labels hb p (2*ε/3) (by positivity) 1 x A
      (fun i hi => by rw [pow_one]; linarith only [near i hi,hε]) sep
    simpa only [pow_one] using H
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
    simp

end BoxFaceRank
```
