```lean
private noncomputable def blockerMean {L : Type*} [DecidableEq L] (q : L → ℝ) :
    List L → Finset L → (Finset L → ℝ) →ₗ[ℝ] ℝ
  | [], S => LinearMap.proj S
  | i :: l, S =>
      q i • blockerMean q l S + (1 - q i) • blockerMean q l (S.erase i)

private theorem blockerMean_hit {L : Type*} [DecidableEq L] (q : L → ℝ)
    (l : List L) (hl : l.Nodup) (S A : Finset L) :
    blockerMean q l S (fun X => if A ⊆ X then 1 else 0) =
      if A ⊆ S then ∏ i ∈ l.toFinset.filter (· ∈ A), q i else 0 := by
  classical
  induction l generalizing S with
  | nil => simp [blockerMean]
  | cons i l ih =>
    obtain ⟨hi, hl'⟩ := List.nodup_cons.mp hl
    have hn : i ∉ l.toFinset.filter (· ∈ A) := by simp [hi]
    change q i * blockerMean q l S _ + (1 - q i) * blockerMean q l (S.erase i) _ = _
    rw [ih (S := S) hl', ih (S := S.erase i) hl']
    by_cases hs : A ⊆ S
    · by_cases ha : i ∈ A
      · have he : ¬ A ⊆ S.erase i := fun h => (Finset.mem_erase.mp (h ha)).1 rfl
        simp [hs, he, ha, Finset.filter_insert, hn]
      · have he : A ⊆ S.erase i := fun a ha' =>
          Finset.mem_erase.mpr ⟨fun e => ha (e ▸ ha'), hs ha'⟩
        simp [hs, he, ha, Finset.filter_insert] <;> ring
    · have he : ¬ A ⊆ S.erase i := fun h =>
        hs (fun a ha => (Finset.mem_erase.mp (h ha)).2)
      simp [hs, he]

private theorem blockerMean_witness {L : Type*} [DecidableEq L] (q : L → ℝ)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (l : List L) (S : Finset L) (f : Finset L → ℝ) :
    ∃ X ⊆ S, blockerMean q l S f ≤ f X := by
  induction l generalizing S with
  | nil => exact ⟨S, fun _ h => h, le_rfl⟩
  | cons i l ih =>
    obtain ⟨X, hX, hx⟩ := ih S
    obtain ⟨Y, hY, hy⟩ := ih (S.erase i)
    by_cases h : blockerMean q l S f ≤ blockerMean q l (S.erase i) f
    · refine ⟨Y, fun _ ha => (Finset.mem_erase.mp (hY ha)).2, le_trans ?_ hy⟩
      change q i * _ + (1 - q i) * _ ≤ _
      nlinarith only [mul_nonneg (hq i).1 (sub_nonneg.mpr h)]
    · refine ⟨X, hX, le_trans ?_ hx⟩
      change q i * _ + (1 - q i) * _ ≤ _
      nlinarith only [mul_nonneg (sub_nonneg.mpr (hq i).2) (sub_nonneg.mpr (le_of_not_ge h))]

private theorem blocker_hit_count {L J : Type*} [DecidableEq L]
    (Z : Finset J) (A : J → Finset L) (X : Finset L) :
    (∑ j ∈ Z, if A j ⊆ X then (1 : ℝ) else 0) =
      ((Z.filter (fun j => A j ⊆ X)).card : ℝ) := by
  rw [← Finset.sum_filter]
  simp

/-- Thin blocker labels, then delete one endpoint of every surviving bad pair.
For applications with `W` outside a maximum independent set `I`, including
all neighbors in `I` among each vertex's blockers ensures that an independent
subset of `U` can replace `I ∩ X`. -/
theorem blocker_thinning_repair {L V : Type*} [Fintype L] [DecidableEq L] [DecidableEq V]
    (I : Finset L) (W : Finset V) (B : V → Finset L)
    (bad good : Finset (V × V)) (q : L → ℝ) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    (w t : ℝ) (hw : 0 ≤ w) :
    ∃ (X : Finset L) (U : Finset V), U ⊆ W ∧ (∀ v ∈ U, B v ⊆ X) ∧
      (∀ e ∈ bad, e.1 ∈ U → e.2 ∉ U) ∧
      (∑ v ∈ W, ∏ i ∈ B v, q i) -
          (∑ e ∈ bad, ∏ i ∈ B e.1 ∪ B e.2, q i) -
          w * (∑ e ∈ good, ∏ i ∈ B e.1 ∪ B e.2, q i) - t * (∑ i ∈ I, q i) ≤
        (U.card : ℝ) - w * ((good.filter (fun e => e.1 ∈ U ∧ e.2 ∈ U)).card : ℝ) -
          t * ((I ∩ X).card : ℝ) := by
  classical
  let hit (A X : Finset L) : ℝ := if A ⊆ X then 1 else 0
  let pairs (E : Finset (V × V)) := ∑ e ∈ E, hit (B e.1 ∪ B e.2)
  let score : Finset L → ℝ :=
    (∑ v ∈ W, hit (B v)) - pairs bad - w • pairs good - t • (∑ i ∈ I, hit {i})
  let M := blockerMean q (Finset.univ : Finset L).toList Finset.univ
  have hm (A : Finset L) : M (hit A) = ∏ i ∈ A, q i := by
    have hh := blockerMean_hit q (Finset.univ : Finset L).toList
      (Finset.nodup_toList (Finset.univ : Finset L)) Finset.univ A
    have hf : (Finset.univ : Finset L).toList.toFinset.filter (· ∈ A) = A := by
      ext i
      simp
    rw [if_pos (Finset.subset_univ A), hf] at hh
    exact hh
  obtain ⟨X, _, hX⟩ := blockerMean_witness q hq (Finset.univ : Finset L).toList
    Finset.univ score
  change M score ≤ score X at hX
  have hav : M score = _ := show M score =
      (∑ v ∈ W, ∏ i ∈ B v, q i) - (∑ e ∈ bad, ∏ i ∈ B e.1 ∪ B e.2, q i) -
        w * (∑ e ∈ good, ∏ i ∈ B e.1 ∪ B e.2, q i) - t * (∑ i ∈ I, q i) by
    simp [score, pairs, map_sum, hm, smul_eq_mul]
  let S := W.filter (fun v => B v ⊆ X)
  let live (E : Finset (V × V)) := E.filter (fun e => B e.1 ∪ B e.2 ⊆ X)
  let K := (live bad).image Prod.fst
  let U := S \ K
  have hS (v : V) (hv : v ∈ U) : v ∈ W ∧ B v ⊆ X :=
    Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1
  refine ⟨X, U, fun v hv => (hS v hv).1, fun v hv => (hS v hv).2, ?_, ?_⟩
  · intro e he h₁ h₂
    exact (Finset.mem_sdiff.mp h₁).2 (Finset.mem_image.mpr
      ⟨e, Finset.mem_filter.mpr ⟨he, Finset.union_subset (hS _ h₁).2 (hS _ h₂).2⟩, rfl⟩)
  · have hI : I.filter (fun i => ({i} : Finset L) ⊆ X) = I ∩ X := by
      ext a
      simp
    have heval : score X = (S.card : ℝ) - ((live bad).card : ℝ) -
        w * ((live good).card : ℝ) - t * ((I ∩ X).card : ℝ) := by
      simp only [score, pairs, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_apply, hit, S, live]
      rw [blocker_hit_count W B X,
        blocker_hit_count bad (fun e => B e.1 ∪ B e.2) X,
        blocker_hit_count good (fun e => B e.1 ∪ B e.2) X,
        blocker_hit_count I (fun i => {i}) X, hI]
    have hsize : S.card ≤ U.card + (live bad).card :=
      calc
        S.card = U.card + (S ∩ K).card := (Finset.card_sdiff_add_card_inter S K).symm
        _ ≤ _ := Nat.add_le_add_left
          ((Finset.card_le_card Finset.inter_subset_right).trans Finset.card_image_le) _
    have hedge : (good.filter (fun e => e.1 ∈ U ∧ e.2 ∈ U)).card ≤ (live good).card := by
      apply Finset.card_le_card
      intro e he
      obtain ⟨hg, h₁, h₂⟩ := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨hg, Finset.union_subset (hS _ h₁).2 (hS _ h₂).2⟩
    rw [hav, heval] at hX
    have h₁ : (S.card : ℝ) ≤ (U.card : ℝ) + ((live bad).card : ℝ) := by exact_mod_cast hsize
    have h₂ : ((good.filter (fun e => e.1 ∈ U ∧ e.2 ∈ U)).card : ℝ) ≤
        ((live good).card : ℝ) := by exact_mod_cast hedge
    linarith only [hX, h₁, mul_le_mul_of_nonneg_left h₂ hw]
```
