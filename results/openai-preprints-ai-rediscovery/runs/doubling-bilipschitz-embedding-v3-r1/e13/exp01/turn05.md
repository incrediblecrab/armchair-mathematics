```lean
namespace BoxWhitneyNet

def Packs (X : Type*) [PseudoMetricSpace X] (b : ℕ) : Prop :=
  ∀ (m : ℕ) (x : X) (t : ℝ), 0 < t → ∀ A : Finset X,
    (∀ y ∈ A, dist y x < (2 : ℝ)^m * t) →
    (∀ y ∈ A, ∀ z ∈ A, y ≠ z → 2*t ≤ dist y z) → A.card ≤ b^m

theorem packs_of_doubling {S : Set RealL2} {b : ℕ} (hb : DoublingAtMost S b) :
    Packs S b := by
  intro m x t ht A hball hsep
  exact prism_pack_labels hb id t ht m x A hball hsep

theorem packs_pullback {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {b : ℕ} (pack : Packs X b) (f : Y ↪ X)
    (hf : ∀ u v, dist (f u) (f v) = dist u v) : Packs Y b := by
  classical
  intro m x t ht A hball hsep
  have H := pack m (f x) t ht (A.map f)
  rw [← Finset.card_map (f := f)]
  apply H
  · intro y hy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hy
    rw [hf]
    exact hball u hu
  · intro y hy z hz hne
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hy
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hz
    rw [hf]
    exact hsep u hu v hv (fun he => hne (congrArg f he))

open Classical in
theorem finite_color {X : Type*} (R : X → X → Prop)
    (sym : ∀ x y, R x y → R y x) (N : ℕ) (A : Finset X)
    (deg : ∀ x ∈ A, (A.filter (R x)).card ≤ N) :
    ∃ f : X → Fin (N+1), ∀ x ∈ A, ∀ y ∈ A, x ≠ y → R x y → f x ≠ f y := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | insert x A hx ih =>
    have mono (y : X) : (A.filter (R y)).card ≤ ((insert x A).filter (R y)).card := by
      apply Finset.card_le_card
      intro z hz
      obtain ⟨hz, hR⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hz, hR⟩
    obtain ⟨f, hf⟩ := ih (fun y hy => (mono y).trans (deg y (Finset.mem_insert_of_mem hy)))
    let bad := (A.filter (R x)).image f
    have hcard : bad.card ≤ N :=
      Finset.card_image_le.trans ((mono x).trans (deg x (Finset.mem_insert_self ..)))
    have spare : ∃ k : Fin (N+1), k ∉ bad := by
      by_contra! h
      have sub : Finset.univ ⊆ bad := fun k _ => h k
      have H := (Finset.card_le_card sub).trans hcard
      simp at H
    obtain ⟨k, hk⟩ := spare
    have fresh (y : X) (hy : y ∈ A) (hr : R x y) : k ≠ f y := by
      intro he
      exact hk (Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, hr⟩, he.symm⟩)
    refine ⟨Function.update f x k, ?_⟩
    intro y hy z hz hyz hr
    by_cases hyx : y = x
    · subst y
      have hzx := Ne.symm hyz
      have hz' := (Finset.mem_insert.mp hz).resolve_left hzx
      simpa only [Function.update_self, Function.update_of_ne hzx] using fresh z hz' hr
    have hy' := (Finset.mem_insert.mp hy).resolve_left hyx
    by_cases hzx : z = x
    · subst z
      simpa only [Function.update_self, Function.update_of_ne hyx] using
        (fresh y hy' (sym _ _ hr)).symm
    have hz' := (Finset.mem_insert.mp hz).resolve_left hzx
    simpa only [Function.update_of_ne hyx, Function.update_of_ne hzx] using hf y hy' z hz' hyz hr

theorem finite_radius_net {X : Type*} [PseudoMetricSpace X]
    (r : X → ℝ) (hr : ∀ x, 0 ≤ r x)
    (slow : ∀ x y, 128 * |r x - r y| ≤ dist x y) (A : Finset X) :
    ∃ C : Finset X, C ⊆ A ∧ (∀ c ∈ C, 0 < r c) ∧
      (∀ c ∈ C, ∀ e ∈ C, c ≠ e → max (r c) (r e) ≤ dist c e) ∧
      ∀ x ∈ A, 0 < r x → ∃ c ∈ C, dist x c ≤ 2*r x := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨∅, by simp⟩
  | insert x A hx ih =>
    obtain ⟨C, hC, pos, sep, cover⟩ := ih
    have sub : C ⊆ insert x A := fun _ h => Finset.mem_insert_of_mem (hC h)
    by_cases hpos : 0 < r x
    · by_cases hit : ∃ e ∈ C, dist x e < max (r x) (r e)
      · obtain ⟨e, he, hd⟩ := hit
        have hn : dist x e ≤ 2*r x := by
          rcases le_total (r e) (r x) with H | H
          · rw [max_eq_left H] at hd
            linarith
          · rw [max_eq_right H] at hd
            linarith only [slow x e, neg_abs_le (r x - r e), hd, hpos]
        refine ⟨C, sub, pos, sep, ?_⟩
        intro y hy hp
        by_cases heq : y = x
        · subst y
          exact ⟨e, he, hn⟩
        exact cover y ((Finset.mem_insert.mp hy).resolve_left heq) hp
      · have gap (e : X) (he : e ∈ C) : max (r x) (r e) ≤ dist x e :=
          le_of_not_gt (fun h => hit ⟨e, he, h⟩)
        refine ⟨insert x C, Finset.insert_subset_insert _ hC, ?_, ?_, ?_⟩
        · intro y hy
          by_cases heq : y = x
          · subst y
            exact hpos
          exact pos y ((Finset.mem_insert.mp hy).resolve_left heq)
        · intro y hy z hz hne
          by_cases hyx : y = x
          · subst y
            exact gap z ((Finset.mem_insert.mp hz).resolve_left hne.symm)
          have hy' := (Finset.mem_insert.mp hy).resolve_left hyx
          by_cases hzx : z = x
          · subst z
            simpa only [max_comm, dist_comm] using gap y hy'
          exact sep y hy' z ((Finset.mem_insert.mp hz).resolve_left hzx) hne
        · intro y hy hp
          by_cases heq : y = x
          · subst y
            exact ⟨x, Finset.mem_insert_self .., by rw [dist_self]; positivity⟩
          obtain ⟨e, he, hd⟩ := cover y ((Finset.mem_insert.mp hy).resolve_left heq) hp
          exact ⟨e, Finset.mem_insert_of_mem he, hd⟩
    · refine ⟨C, sub, pos, sep, ?_⟩
      intro y hy hp
      by_cases heq : y = x
      · subst y
        exact (hpos hp).elim
      exact cover y ((Finset.mem_insert.mp hy).resolve_left heq) hp

theorem colored_radius_net {X : Type*} [PseudoMetricSpace X] {b : ℕ} (pack : Packs X b)
    (r : X → ℝ) (hr : ∀ x, 0 ≤ r x)
    (slow : ∀ x y, 128 * |r x - r y| ≤ dist x y)
    (Q : ℝ) (hQ : 1 ≤ Q) (m : ℕ) (hm : 2*Q*(Q+1) ≤ (2 : ℝ)^m) (A : Finset X) :
    ∃ C : Finset X, C ⊆ A ∧ (∀ c ∈ C, 0 < r c) ∧
      (∀ x ∈ A, 0 < r x → ∃ c ∈ C, dist x c ≤ 2*r x) ∧
      ∃ col : X → Fin (b^m+1), ∀ c ∈ C, ∀ e ∈ C, c ≠ e → col c = col e →
        Q * min (r c) (r e) ≤ dist c e := by
  classical
  obtain ⟨C, hC, pos, sep, cover⟩ := finite_radius_net r hr slow A
  let R (c e : X) : Prop := dist c e < Q * min (r c) (r e)
  have sym (x y : X) : R x y → R y x := by
    simpa only [R, dist_comm y x, min_comm (r y) (r x)] using (id : R x y → R x y)
  have den : 0 < 2*(Q+1) := by linarith
  have deg (c : X) (hc : c ∈ C) : (C.filter (R c)).card ≤ b^m := by
    let t := r c / (2*(Q+1))
    have ht : 0 < t := div_pos (pos c hc) den
    have H (e : X) (he : e ∈ C.filter (R c)) :
        dist c e < Q*r c ∧ dist c e < Q*r e := by
      have h : dist c e < Q * min (r c) (r e) := (Finset.mem_filter.mp he).2
      exact ⟨h.trans_le (mul_le_mul_of_nonneg_left (min_le_left ..) (by linarith)),
        h.trans_le (mul_le_mul_of_nonneg_left (min_le_right ..) (by linarith))⟩
    apply pack m c t ht
    · intro e he
      rw [dist_comm e c]
      apply (H e he).1.trans_le
      dsimp [t]
      rw [← mul_div_assoc, le_div_iff₀ den]
      have h := mul_le_mul_of_nonneg_right hm (hr c)
      linarith only [h]
    · intro e he z hz hne
      have near := (H e he).2
      have bound : 2*t ≤ r e := by
        dsimp [t]
        rw [← mul_div_assoc, div_le_iff₀ den]
        linarith only [near, slow c e, le_abs_self (r c - r e),
          abs_nonneg (r c - r e)]
      exact (bound.trans (le_max_left ..)).trans
        (sep e (Finset.mem_filter.mp he).1 z (Finset.mem_filter.mp hz).1 hne)
  obtain ⟨col, hcol⟩ := finite_color R sym (b^m) C deg
  exact ⟨C, hC, pos, cover, col, fun c hc e he hne eqc =>
    le_of_not_gt (fun h => hcol c hc e he hne h eqc)⟩

end BoxWhitneyNet
```
