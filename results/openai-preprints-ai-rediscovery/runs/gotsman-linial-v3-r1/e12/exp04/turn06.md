```lean
def lrActive (a b t : ℝ) : Prop :=
  if a < 0 then ¬ 0 ≤ a*t+b else 0 ≤ a*t+b

theorem lrActive_mono {a b s t : ℝ} (hst : s ≤ t) :
    lrActive a b s → lrActive a b t := by
  by_cases ha : a < 0
  · simp only [lrActive, ha, ite_true]
    intro hs ht
    exact hs (ht.trans (add_le_add (mul_le_mul_of_nonpos_left hst ha.le) le_rfl))
  · simp only [lrActive, ha, ite_false]
    intro hs
    exact hs.trans (add_le_add (mul_le_mul_of_nonneg_left hst (le_of_not_gt ha)) le_rfl)

theorem lr_initial_cut {n : ℕ} (R : Fin n → Prop)
    (h : ∀ i j, i ≤ j → R j → R i) :
    ∃ k : ℕ, ∀ i : Fin n, R i ↔ i.val < k := by
  classical
  by_cases hall : ∀ i, R i
  · exact ⟨n, fun i => iff_of_true (hall i) i.isLt⟩
  obtain ⟨u, hu⟩ := not_forall.mp hall
  let S := Finset.univ.filter fun i => ¬ R i
  have memS (i : Fin n) : i ∈ S ↔ ¬ R i := by simp [S]
  have hn : S.Nonempty := ⟨u, (memS u).mpr hu⟩
  let j := S.min' hn
  have hj : ¬ R j := (memS j).mp (S.min'_mem hn)
  refine ⟨j.val, fun i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
  · by_contra hji
    exact hj (h j i (le_of_not_gt hji) hi)
  · by_contra hni
    have hji : j ≤ i := S.min'_le i ((memS i).mpr hni)
    exact (not_le_of_gt hi) hji

noncomputable def lrOrderBits {n : ℕ} (a : Fin n → ℝ) (p : Fin n ≃ Fin n) :
    Cube n ≃ Cube n where
  toFun x i := if a (p i) < 0 then !(x (p i)) else x (p i)
  invFun y j := if a j < 0 then !(y (p.symm j)) else y (p.symm j)
  left_inv x := by
    funext j
    by_cases h : a j < 0 <;> simp [h]
  right_inv y := by
    funext i
    by_cases h : a (p i) < 0 <;> simp [h]

theorem lr_rank_one_order {n : ℕ} {α : Type*} [Fintype α]
    (a b : Fin n → ℝ) (T : α → ℝ) :
    ∃ e : Cube n ≃ Cube n, ∀ (x : Cube n) (t : α), ∃ k : ℕ,
      (∑ i : Fin n, cubeCoord x i * thresholdSign (a i * T t + b i)) =
        2 * (∑ i : Fin n, if i.val < k then cubeCoord (e x) i else 0) -
        ∑ i : Fin n, cubeCoord (e x) i := by
  classical
  let S (i : Fin n) := Finset.univ.filter fun t : α => ¬ lrActive (a i) (b i) (T t)
  have memS (i : Fin n) (t : α) : t ∈ S i ↔ ¬ lrActive (a i) (b i) (T t) := by
    simp [S]
  have nested (i j : Fin n) (hc : (S i).card ≤ (S j).card) (t : α)
      (hj : lrActive (a j) (b j) (T t)) : lrActive (a i) (b i) (T t) := by
    by_contra hi
    have sub : S j ⊆ S i := by
      intro y hy
      have hyj := (memS j y).mp hy
      have hyt : T y ≤ T t := le_of_not_gt fun h => hyj (lrActive_mono h.le hj)
      exact (memS i y).mpr fun hyi => hi (lrActive_mono hyt hyi)
    have he : S j = S i := Finset.eq_of_subset_of_card_le sub hc
    have ht := (memS i t).mpr hi
    rw [← he] at ht
    exact ((memS j t).mp ht) hj
  let p := Tuple.sort (fun i : Fin n => (S i).card)
  have hp (i j : Fin n) (hij : i ≤ j) : (S (p i)).card ≤ (S (p j)).card :=
    Tuple.monotone_sort (fun i : Fin n => (S i).card) hij
  refine ⟨lrOrderBits a p, fun x t => ?_⟩
  obtain ⟨k, hk⟩ := lr_initial_cut (fun i => lrActive (a (p i)) (b (p i)) (T t))
    (fun i j hij => nested (p i) (p j) (hp i j hij) t)
  refine ⟨k, ?_⟩
  have coord (i : Fin n) :
      cubeCoord x (p i) * thresholdSign (a (p i) * T t + b (p i)) =
        if lrActive (a (p i)) (b (p i)) (T t) then cubeCoord (lrOrderBits a p x) i
        else -cubeCoord (lrOrderBits a p x) i := by
    by_cases ha : a (p i) < 0 <;>
      by_cases hg : 0 ≤ a (p i)*T t + b (p i) <;>
      cases hx : x (p i) <;> norm_num [lrActive, lrOrderBits, cubeCoord, thresholdSign, ha, hg, hx]
  calc
    _ = ∑ i : Fin n, cubeCoord x (p i) * thresholdSign (a (p i) * T t + b (p i)) :=
      (Equiv.sum_comp p (fun j => cubeCoord x j * thresholdSign (a j * T t + b j))).symm
    _ = _ := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [coord, hk i]
      split_ifs <;> ring
```
