```lean
-- Any q+1 cube vertices can be distinguished using at most q coordinates.
private theorem orbitQuery_separate {I : Type} [Fintype I]
    (x : I → Bool) (Q : Finset (I → Bool)) :
    ∃ A : Finset I, A.card ≤ Q.card ∧
      ∀ u ∈ insert x Q, ∀ v ∈ insert x Q,
        (∀ i ∈ A, u i = v i) → u = v := by
  classical
  induction Q using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp⟩
  | @insert y Q hy ih =>
    obtain ⟨A, hA, sep⟩ := ih
    suffices hh : ∃ D : Finset I, A ⊆ D ∧ D.card ≤ (insert y Q).card ∧
        ∀ v ∈ insert x Q, (∀ i ∈ D, y i = v i) → y = v by
      obtain ⟨D, hAD, hD, hnew⟩ := hh
      refine ⟨D, hD, ?_⟩
      intro u hu v hv huv
      have mem (w : I → Bool) (hw : w ∈ insert x (insert y Q)) :
          w = y ∨ w ∈ insert x Q := by
        simp only [Finset.mem_insert] at hw ⊢
        tauto
      rcases mem u hu with h | hu'
      · subst u
        rcases mem v hv with h | hv'
        · exact h.symm
        · exact hnew v hv' huv
      · rcases mem v hv with h | hv'
        · subst v
          exact (hnew u hu' (fun i hi => (huv i hi).symm)).symm
        · exact sep u hu' v hv' (fun i hi => huv i (hAD hi))
    by_cases bad : ∃ v ∈ insert x Q, v ≠ y ∧ ∀ i ∈ A, y i = v i
    · obtain ⟨v, hv, hne, heq⟩ := bad
      have diff : ∃ i, y i ≠ v i := by
        by_contra! hall
        exact hne (funext hall).symm
      obtain ⟨i, hi⟩ := diff
      refine ⟨insert i A, fun _ hj => Finset.mem_insert_of_mem hj, ?_, ?_⟩
      · by_cases hmem : i ∈ A <;> simp [hmem, hy] <;> omega
      · intro w hw h
        have hvw : v = w := sep v hv w hw (fun j hj =>
          (heq j hj).symm.trans (h j (Finset.mem_insert_of_mem hj)))
        subst w
        exact (hi (h i (by simp))).elim
    · refine ⟨A, fun _ hj => hj, ?_, ?_⟩
      · simp [hy] <;> omega
      · intro v hv h
        by_contra hn
        exact bad ⟨v, hv, Ne.symm hn, h⟩

theorem orbitQuery_interpolate {I : Type} [Fintype I] (x : I → Bool)
    (Q : Finset (I → Bool)) (f : (I → Bool) → Bool) :
    ∃ h : (I → Bool) → Bool,
      (∀ u ∈ insert x Q, h u = f u) ∧ sensitivity h ≤ Q.card := by
  classical
  obtain ⟨A, hA, sep⟩ := orbitQuery_separate x Q
  let proj (z : I → Bool) : A → Bool := fun i => z i.val
  let g (w : A → Bool) : Bool :=
    decide (∃ v ∈ insert x Q, proj v = w ∧ f v = true)
  refine ⟨fun z => g (proj z), ?_, ?_⟩
  · intro u hu
    cases hf : f u with
    | false =>
      have hn : ¬ ∃ v ∈ insert x Q, proj v = proj u ∧ f v = true := by
        rintro ⟨v, hv, hp, ht⟩
        have e : v = u := sep v hv u hu (fun i hi => congrFun hp ⟨i, hi⟩)
        simpa [e, hf] using ht
      simp [g, hn]
    | true =>
      have yes : ∃ v ∈ insert x Q, proj v = proj u ∧ f v = true :=
        ⟨u, hu, rfl, hf⟩
      simp [g, yes]
  · unfold sensitivity
    apply Finset.sup_le
    intro z _
    refine le_trans (b := A.card) ?_ hA
    unfold sensitivityAt
    apply Finset.card_le_card
    intro j hj
    by_contra hn
    apply (Finset.mem_filter.mp hj).2
    apply congrArg g
    funext i
    have hij : i.val ≠ j := by
      intro e
      exact hn (e ▸ i.property)
    simp [proj, flip, hij]

-- Without prescribed witness pins, s queried neighbors in orbitQuery_cutoff
-- is sharp, even if the smaller query sets may contain arbitrary vertices.
-- One strictly positive weight function works for every cell simultaneously.
theorem orbitQuery_fullSupport_below {I : Type} [Fintype I] (s : ℕ) :
    ∃ w : ((I → Bool) → Bool) → ℝ, (∀ f, 0 < w f) ∧
      ∀ (x : I → Bool) (Q : Finset (I → Bool)), Q.card < s →
        ∀ labels : (I → Bool) → Bool,
          (∑ g ∈ Finset.univ.filter (fun g : (I → Bool) → Bool =>
              ∀ u ∈ insert x Q, g u = labels u),
            w g * ((sensitivityAt g x : ℝ) - (s : ℝ))) < 0 := by
  classical
  let M : ℝ := ∑ g : (I → Bool) → Bool, (sensitivity g : ℝ)
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  let W (g : (I → Bool) → Bool) : ℝ := if sensitivity g < s then M + 1 else 1
  refine ⟨W, ?_, ?_⟩
  · intro g
    dsimp only [W]
    split <;> linarith
  · intro x Q hQ labels
    let R := Finset.univ.filter (fun g : (I → Bool) → Bool =>
      ∀ u ∈ insert x Q, g u = labels u)
    let cost (g : (I → Bool) → Bool) := W g * ((sensitivityAt g x : ℝ) - s)
    change (∑ g ∈ R, cost g) < 0
    obtain ⟨h, hagree, hs⟩ := orbitQuery_interpolate x Q labels
    have hmem : h ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hagree⟩
    have hlow : sensitivity h < s := hs.trans_lt hQ
    have pt (g : (I → Bool) → Bool) : sensitivityAt g x ≤ sensitivity g := by
      unfold sensitivity
      apply Finset.le_sup (f := sensitivityAt g)
      exact Finset.mem_univ _
    have hM1 : 0 ≤ M + 1 := by linarith
    have upper (g : (I → Bool) → Bool) : cost g ≤ (sensitivity g : ℝ) := by
      by_cases hl : sensitivity g < s
      · have hn : (sensitivityAt g x : ℝ) - s ≤ 0 := by
          apply sub_nonpos.mpr
          exact_mod_cast (pt g).trans hl.le
        exact le_trans (by simpa [cost, W, hl] using
          mul_nonpos_of_nonneg_of_nonpos hM1 hn) (Nat.cast_nonneg _)
      · simp only [cost, W, if_neg hl, one_mul]
        have hv : (sensitivityAt g x : ℝ) ≤ (sensitivity g : ℝ) := by
          exact_mod_cast pt g
        linarith [Nat.cast_nonneg (α := ℝ) s]
    have hneg : cost h ≤ -(M + 1) := by
      have hn : sensitivityAt h x + 1 ≤ s := Nat.succ_le_of_lt ((pt h).trans_lt hlow)
      have hr : (sensitivityAt h x : ℝ) + 1 ≤ (s : ℝ) := by exact_mod_cast hn
      have hd : (sensitivityAt h x : ℝ) - s ≤ -1 := by linarith
      simpa [cost, W, hlow] using mul_le_mul_of_nonneg_left hd hM1
    have hsum : (∑ g ∈ R.erase h, cost g) ≤ M := calc
      _ ≤ ∑ g ∈ R.erase h, (sensitivity g : ℝ) :=
        Finset.sum_le_sum (fun g _ => upper g)
      _ ≤ M := by
        dsimp only [M]
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        intro g _ _
        exact Nat.cast_nonneg _
    rw [← Finset.sum_erase_add R cost hmem]
    linarith
```
