```lean
namespace FractionalRowGuards

private theorem interaction_insert {K : Type} (w : K → K → ℝ)
    (diag : ∀ i, w i i = 0) {i : K} {S : Finset K} (hi : i ∉ S) :
    (∑ j ∈ insert i S, ∑ k ∈ insert i S, w j k) =
      (∑ j ∈ S, ∑ k ∈ S, w j k) + (∑ k ∈ S, w i k) + ∑ j ∈ S, w j i := by
  classical
  simp only [Finset.sum_insert hi, diag, zero_add, Finset.sum_add_distrib] <;> ring

private theorem interpolate {K : Type} (w : K → K → ℝ)
    (diag : ∀ i, w i i = 0) (p : K → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (U : Finset K) (a : K → ℝ) (z : ℝ)
    (cut : ∀ S ⊆ U, (∑ i ∈ S, a i) ≤ z + ∑ i ∈ S, ∑ j ∈ S, w i j) :
    (∑ i ∈ U, p i * a i) ≤ z + ∑ i ∈ U, ∑ j ∈ U, p i * p j * w i j := by
  classical
  induction U using Finset.induction_on generalizing a z with
  | empty => simpa using cut ∅ (Finset.Subset.rfl)
  | @insert i U hi ih =>
    have h₀ := ih (a := a) (z := z) (fun S hS =>
      cut S (hS.trans (Finset.subset_insert _ _)))
    have h₁ := ih (a := fun j => a j - w i j - w j i) (z := z - a i) (by
      intro S hS
      have hiS : i ∉ S := fun h => hi (hS h)
      have hh := cut (insert i S) (by
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (hS hj))
      rw [Finset.sum_insert hiS, interaction_insert w diag hiS] at hh
      simp only [Finset.sum_sub_distrib]
      linarith)
    simp only [mul_sub, Finset.sum_sub_distrib] at h₁
    have left_cross :
        (∑ j ∈ U, p i * p j * w i j) = p i * ∑ j ∈ U, p j * w i j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have right_cross :
        (∑ j ∈ U, p j * p i * w j i) = p i * ∑ j ∈ U, p j * w j i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [Finset.sum_insert hi,
      interaction_insert (fun j k => p j * p k * w j k) (fun j => by simp [diag]) hi,
      left_cross, right_cross]
    nlinarith only [mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr (hp i).2),
      mul_le_mul_of_nonneg_left h₁ (hp i).1]

theorem fractional_row_guard_bound {I K : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) (U : Finset K) (row : K → Finset I)
    (disj : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → Disjoint (row i) (row j))
    (w : K → K → ℝ) (nonneg : ∀ i j, 0 ≤ w i j) (diag : ∀ i, w i i = 0)
    (guard : ∀ i ∈ U, ∀ T ⊆ U, i ∉ T → ∀ A ⊆ T.biUnion row,
      f (flip x (row i ∪ A)) = f x → 1 ≤ ∑ j ∈ T, w i j)
    (p : K → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    (∑ i ∈ U, p i) ≤ (sensitivity f : ℝ) +
      ∑ i ∈ U, ∑ j ∈ U, p i * p j * w i j := by
  classical
  suffices cut : ∀ S ⊆ U, (∑ _i ∈ S, (1 : ℝ)) ≤
      (sensitivity f : ℝ) + ∑ i ∈ S, ∑ j ∈ S, w i j by
    simpa using interpolate w diag p hp U (fun _ => 1) (sensitivity f) cut
  intro S hSU
  let V := S.biUnion row
  let Q := V.powerset.filter fun D => f (flip x D) = f x
  have hempty : flip x (∅ : Finset I) = x := by
    funext k
    simp [flip]
  have he : ∅ ∈ Q := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), congrArg f hempty⟩
  obtain ⟨D, hD, hmax⟩ := Finset.exists_max_image Q Finset.card ⟨∅, he⟩
  have hDV : D ⊆ V := Finset.mem_powerset.mp (Finset.mem_filter.mp hD).1
  have same : f (flip x D) = f x := (Finset.mem_filter.mp hD).2
  have boundary : V \ D ⊆ Finset.univ.filter
      (fun k => f (flip (flip x D) {k}) ≠ f (flip x D)) := by
    intro k hk
    obtain ⟨hkV, hkD⟩ := Finset.mem_sdiff.mp hk
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    have step : flip (flip x D) {k} = flip x (insert k D) := by
      funext j
      by_cases hj : j = k
      · subst j
        simp [flip, hkD]
      · simp [flip, hj]
    intro h
    have hm : insert k D ∈ Q := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨hkV, hDV⟩),
        step ▸ h.trans same⟩
    have hc := hmax (insert k D) hm
    simp [hkD] at hc
  have bd : (V \ D).card ≤ sensitivity f := calc
    _ ≤ sensitivityAt f (flip x D) := Finset.card_le_card boundary
    _ ≤ _ := Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ _)
  let L := S.filter fun i => ¬ row i ⊆ D
  have hLS : L ⊆ S := Finset.filter_subset _ _
  have pick (i : ↥L) : ∃ k, k ∈ row i.val ∧ k ∉ D := by
    by_contra! h
    exact (Finset.mem_filter.mp i.property).2 h
  choose sel hsel hout using pick
  let hit (i : ↥L) : ↥(V \ D) := ⟨sel i, Finset.mem_sdiff.mpr
    ⟨Finset.mem_biUnion.mpr ⟨i.val, hLS i.property, hsel i⟩, hout i⟩⟩
  have inj : Function.Injective hit := by
    intro i j hij
    by_contra ne
    have hne : i.val ≠ j.val := fun e => ne (Subtype.ext e)
    have e : sel i = sel j := congrArg Subtype.val hij
    exact Finset.disjoint_left.mp
      (disj _ (hSU (hLS i.property)) _ (hSU (hLS j.property)) hne)
      (hsel i) (e.symm ▸ hsel j)
  have cardL : L.card ≤ (V \ D).card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective hit inj
  have pay (i : K) (hi : i ∈ S) (hrow : row i ⊆ D) :
      1 ≤ ∑ j ∈ S, w i j := by
    let A := D \ row i
    have hA : A ⊆ (S.erase i).biUnion row := by
      intro k hk
      obtain ⟨hkD, hkR⟩ := Finset.mem_sdiff.mp hk
      obtain ⟨j, hj, hjk⟩ := Finset.mem_biUnion.mp (hDV hkD)
      have hne : j ≠ i := fun e => hkR (e ▸ hjk)
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_erase.mpr ⟨hne, hj⟩, hjk⟩
    have eqD : row i ∪ A = D := by
      ext k
      simp only [A, Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro (h | h)
        · exact hrow h
        · exact h.1
      · intro h
        by_cases hr : k ∈ row i
        · exact Or.inl hr
        · exact Or.inr ⟨h, hr⟩
    have hh := guard i (hSU hi) (S.erase i) ((Finset.erase_subset _ _).trans hSU)
      (Finset.notMem_erase i S) A hA (by simpa only [eqD] using same)
    exact hh.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      (fun j _ _ => nonneg i j))
  have point (i : K) (hi : i ∈ S) :
      (1 : ℝ) ≤ (if i ∈ L then 1 else 0) + ∑ j ∈ S, w i j := by
    by_cases h : i ∈ L
    · simpa [h] using Finset.sum_nonneg (fun j (_ : j ∈ S) => nonneg i j)
    · have hrow : row i ⊆ D := by
        by_contra hn
        exact h (Finset.mem_filter.mpr ⟨hi, hn⟩)
      simpa [h] using pay i hi hrow
  have filt : S.filter (fun i => i ∈ L) = L := by
    ext i
    exact Finset.mem_filter.trans ⟨And.right, fun h => ⟨hLS h, h⟩⟩
  have cnt : (∑ i ∈ S, if i ∈ L then (1 : ℝ) else 0) = L.card := by
    rw [← Finset.sum_filter, filt]
    simp
  have total := Finset.sum_le_sum point
  rw [Finset.sum_add_distrib, cnt] at total
  have hreal : (L.card : ℝ) ≤ (sensitivity f : ℝ) := by exact_mod_cast cardL.trans bd
  exact total.trans (add_le_add hreal le_rfl)

theorem card_le_of_average_guard_cost {I K : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) (U : Finset K) (row : K → Finset I)
    (disj : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → Disjoint (row i) (row j))
    (w : K → K → ℝ) (nonneg : ∀ i j, 0 ≤ w i j) (diag : ∀ i, w i i = 0)
    (guard : ∀ i ∈ U, ∀ T ⊆ U, i ∉ T → ∀ A ⊆ T.biUnion row,
      f (flip x (row i ∪ A)) = f x → 1 ≤ ∑ j ∈ T, w i j)
    (g : ℝ) (hg : 1 ≤ 2 * g)
    (cost : (∑ i ∈ U, ∑ j ∈ U, w i j) ≤ (U.card : ℝ) * g) :
    (U.card : ℝ) ≤ 4 * g * (sensitivity f : ℝ) := by
  classical
  let t : ℝ := 1 / (2 * g)
  have hpos : 0 < 2 * g := by linarith
  have ht₀ : 0 ≤ t := div_nonneg zero_le_one hpos.le
  have ht₁ : t ≤ 1 := (div_le_iff₀ hpos).2 (by linarith)
  have h := fractional_row_guard_bound f x U row disj w nonneg diag guard
    (fun _ => t) (fun _ => ⟨ht₀, ht₁⟩)
  have fac : (∑ i ∈ U, ∑ j ∈ U, t * t * w i j) =
      t * t * (∑ i ∈ U, ∑ j ∈ U, w i j) := by
    simp only [Finset.mul_sum]
  rw [fac] at h
  simp only [Finset.sum_const, nsmul_eq_mul] at h
  have hm := mul_le_mul_of_nonneg_left cost (mul_nonneg ht₀ ht₀)
  have hbudget : (U.card : ℝ) * t - t * t * ((U.card : ℝ) * g) ≤
      (sensitivity f : ℝ) := by linarith only [h, hm]
  have hg₀ : g ≠ 0 := by linarith
  calc
    (U.card : ℝ) = (4 * g) * ((U.card : ℝ) * t - t * t * ((U.card : ℝ) * g)) := by
      dsimp [t]
      field_simp [hg₀] <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hbudget (by linarith)

end FractionalRowGuards
```
