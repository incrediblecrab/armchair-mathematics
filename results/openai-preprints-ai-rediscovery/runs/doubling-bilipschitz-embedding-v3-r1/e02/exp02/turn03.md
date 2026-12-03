```lean
theorem transverse_two_cover_bound {S : Set RealL2} {b : ℕ}
    (hb : DoublingAtMost S b) {I : Type*} [Fintype I] (v : I → S)
    (x : S) {δ : ℝ} (hδ : 0 < δ)
    (hin : ∀ i, dist (v i) x < 2*δ)
    (hsep : ∀ i j, i ≠ j → δ ≤ dist (v i) (v j)) :
    Fintype.card I ≤ b*b := by
  classical
  obtain ⟨C, hC, hcov⟩ := hb x (2*δ) (by linarith)
  have first (i : I) : ∃ e : C, dist (v i) (e : S) < δ := by
    obtain ⟨z, hz, hd⟩ := hcov (v i) (hin i)
    exact ⟨⟨z, hz⟩, by linarith⟩
  choose c hc using first
  have second (e : C) := hb (e : S) δ hδ
  choose B hB hBcov using second
  have leaf (i : I) : ∃ z : B (c i), dist (v i) (z : S) < δ/2 := by
    obtain ⟨z, hz, hd⟩ := hBcov (c i) (v i) (hc i)
    exact ⟨⟨z, hz⟩, hd⟩
  choose z hz using leaf
  let g (i : I) : (Σ e : C, ↥(B e)) := ⟨c i, z i⟩
  have inj : Function.Injective g := by
    intro i j eq
    by_contra hij
    have eqz : (z i : S) = (z j : S) :=
      congrArg (fun w : (Σ e : C, ↥(B e)) => (w.2 : S)) eq
    have h := dist_triangle (v i) (z i : S) (v j)
    rw [eqz, dist_comm (z j : S) (v j)] at h
    linarith [hz i, hz j, hsep i j hij, show dist (v i) (z j : S) < δ/2 from eqz ▸ hz i]
  calc
    Fintype.card I ≤ Fintype.card (Σ e : C, ↥(B e)) :=
      Fintype.card_le_of_injective g inj
    _ = ∑ e : C, (B e).card := by simp [Fintype.card_sigma]
    _ ≤ ∑ _e : C, b := Finset.sum_le_sum (fun e _ => hB e)
    _ ≤ b*b := by simpa using Nat.mul_le_mul_right b hC

-- For 2m balanced blocks on chords incident to one fixed endpoint, let
-- t be the squared cosine product through m blocks, and R the leaf norm.
theorem transverse_fresh_tail_obstruction {S : Set RealL2} {b m : ℕ}
    (hb : DoublingAtMost S b) (v : (Fin m → Bool) → S)
    (z : RealL2) {R t : ℝ} (hR : 0 < R) (ht : t < 1)
    (hradius : ∀ i, dist (v i).val z ^ 2 ≤ R^2*(1-t^2))
    (htails : ∀ i j, i ≠ j →
      2*R^2*(1-t) ≤ dist (v i) (v j)^2) :
    2^m ≤ b*b := by
  let δ := Real.sqrt (2*R^2*(1-t))
  have hrad : 0 < 2*R^2*(1-t) := by
    have := sub_pos.mpr ht
    positivity
  have hδ : 0 < δ := Real.sqrt_pos.2 hrad
  have hδsq : δ^2 = 2*R^2*(1-t) := Real.sq_sqrt hrad.le
  have hgap : R^2*(1-t^2) < δ^2 := by
    rw [hδsq]
    nlinarith only [mul_pos (sq_pos_of_pos hR) (sq_pos_of_pos (sub_pos.mpr ht))]
  have hz (i) : dist (v i).val z < δ := by
    by_contra! h
    exact (not_le_of_gt ((hradius i).trans_lt hgap))
      (pow_le_pow_left₀ hδ.le h 2)
  let o : Fin m → Bool := fun _ => false
  have hin (i) : dist (v i) (v o) < 2*δ := by
    change dist (v i).val (v o).val < 2*δ
    have h := dist_triangle (v i).val z (v o).val
    rw [dist_comm z (v o).val] at h
    linarith [hz i, hz o]
  have hsep (i j) (hij : i ≠ j) : δ ≤ dist (v i) (v j) := by
    by_contra! h
    have hlt := pow_lt_pow_left₀ h (dist_nonneg : 0 ≤ dist (v i) (v j)) (by decide : 2 ≠ 0)
    linarith only [hlt, hδsq, htails i j hij]
  simpa using transverse_two_cover_bound hb v (v o) hδ hin hsep
```
