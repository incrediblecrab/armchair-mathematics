```lean
namespace NegativeEdgeScreen

variable {n : ℕ}

def up (g : Finset (Fin n) → Bool) (X : Finset (Fin n)) :=
  Finset.univ.filter fun i => i ∉ X ∧ g (insert i X) ≠ g X

def down (g : Finset (Fin n) → Bool) (X : Finset (Fin n)) :=
  X.filter fun i => g (X.erase i) ≠ g X

/-- A negative edge in direction `j` has a small negative edge in the same
direction below it. Its lower endpoint also contains a small accepting set. -/
theorem negative_edge_core (g : Finset (Fin n) → Bool) (r : ℕ)
    (hfalse : ∀ X, g X = false → (down g X).card ≤ 2)
    (hbad : ∀ X, g X = true → ∀ j, j ∉ X → g (insert j X) = false →
      (down g X).card ≤ r)
    (j : Fin n) (X : Finset (Fin n)) :
    j ∉ X → g X = true → g (insert j X) = false →
    ∃ Z ⊆ X, g Z = true ∧ g (insert j Z) = false ∧ Z.card ≤ r + 1 ∧
      ∃ T ⊆ Z, T.card ≤ r ∧ g T = true := by
  classical
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    intro hj hx hy
    by_cases step : ∃ a ∈ X, g (X.erase a) = true ∧
        g (insert j (X.erase a)) = false
    · obtain ⟨a, ha, ht, hf⟩ := step
      obtain ⟨Z, hZ, rest⟩ := ih (X.erase a) (Finset.erase_ssubset ha)
        (fun h => hj (Finset.mem_of_mem_erase h)) ht hf
      exact ⟨Z, hZ.trans (Finset.erase_subset _ _), rest⟩
    let E := X \ down g X
    have keep (a : Fin n) (ha : a ∈ E) : g (X.erase a) = true := by
      obtain ⟨haX, hnot⟩ := Finset.mem_sdiff.mp ha
      by_contra hn
      exact hnot (Finset.mem_filter.mpr ⟨haX, by simpa only [hx] using hn⟩)
    have sub : insert j E ⊆ down g (insert j X) := by
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _,
          by simp [Finset.erase_insert hj, hx, hy]⟩
      · have haX := (Finset.mem_sdiff.mp ha).1
        have haj : a ≠ j := by rintro rfl; exact hj haX
        have he : (insert j X).erase a = insert j (X.erase a) := by
          ext v
          simp only [Finset.mem_erase, Finset.mem_insert]
          grind
        have lift : g (insert j (X.erase a)) = true := by
          cases hf : g (insert j (X.erase a)) with
          | false => exact (step ⟨a, haX, keep a ha, hf⟩).elim
          | true => rfl
        exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem haX, by simp [he, lift, hy]⟩
    have hjE : j ∉ E := fun h => hj (Finset.mem_sdiff.mp h).1
    have he1 : E.card + 1 ≤ (down g (insert j X)).card := by
      simpa [hjE] using Finset.card_le_card sub
    have he2 : E.card = X.card - (down g X).card :=
      Finset.card_sdiff_of_subset (show down g X ⊆ X from Finset.filter_subset _ _)
    have hd := hbad X hx j hj hy
    have hf := hfalse (insert j X) hy
    refine ⟨X, fun _ h => h, hx, hy, by omega, ?_⟩
    by_cases hc : X.card ≤ r
    · exact ⟨X, fun _ h => h, hc, hx⟩
    · obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < E.card by omega)
      have haX := (Finset.mem_sdiff.mp ha).1
      refine ⟨X.erase a, Finset.erase_subset _ _, ?_, keep a ha⟩
      rw [Finset.card_erase_of_mem haX]
      omega

private theorem disjoint_sub {X Y H : Finset (Fin n)} (hs : X ⊆ Y)
    (hd : Disjoint Y H) : Disjoint X H :=
  Finset.disjoint_left.mpr fun _ hi => Finset.disjoint_left.mp hd (hs hi)

/-- A transversal of the accepting sets of size at most `r` extends, at
cost at most `k`, to a transversal of *every* accepting set. -/
theorem extend_small_transversal (g : Finset (Fin n) → Bool) (r k : ℕ)
    (hzero : g ∅ = false)
    (hfalse : ∀ X, g X = false → (down g X).card ≤ 2)
    (hbad : ∀ X, g X = true → ∀ j, j ∉ X → g (insert j X) = false →
      (down g X).card ≤ r)
    (hup : ∀ X, g X = false → (up g X).card ≤ k)
    (H : Finset (Fin n))
    (small : ∀ T, T.card ≤ r → g T = true → ¬Disjoint T H) :
    ∃ K : Finset (Fin n), H ⊆ K ∧ K.card ≤ H.card + k ∧
      ∀ X, g X = true → ¬Disjoint X K := by
  classical
  have mono (S : Finset (Fin n)) :
      Disjoint S H → ∀ A ⊆ S, g A = true → g S = true := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      intro hd A hAS hA
      by_cases h : S ⊆ A
      · have e : A = S := Finset.ext fun _ => ⟨fun hi => hAS hi, fun hi => h hi⟩
        exact e ▸ hA
      obtain ⟨j, hjs, hja⟩ := Finset.not_subset.mp h
      have sub : A ⊆ S.erase j := by
        intro a ha
        exact Finset.mem_erase.mpr ⟨by rintro rfl; exact hja ha, hAS ha⟩
      have ht := ih (S.erase j) (Finset.erase_ssubset hjs)
        (disjoint_sub (Finset.erase_subset _ _) hd) A sub hA
      cases hs : g S with
      | true => rfl
      | false =>
        have hz : g (insert j (S.erase j)) = false := by
          simpa only [Finset.insert_erase hjs] using hs
        obtain ⟨Z, hZ, _, _, _, T, hT, hc, htrue⟩ :=
          negative_edge_core g r hfalse hbad j (S.erase j) (by simp) ht hz
        exact (small T hc htrue
          (disjoint_sub (hT.trans (hZ.trans (Finset.erase_subset _ _))) hd)).elim
  let pool := Finset.univ.filter fun M : Finset (Fin n) => Disjoint M H ∧ g M = false
  have hemp : (∅ : Finset (Fin n)) ∈ pool :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hzero]⟩
  obtain ⟨M, hM, hmax⟩ := Finset.exists_max_image pool (fun S => S.card) ⟨_, hemp⟩
  obtain ⟨hdM, hfM⟩ := (Finset.mem_filter.mp hM).2
  refine ⟨H ∪ up g M, (fun _ hi => Finset.mem_union_left _ hi),
    (Finset.card_union_le _ _).trans (Nat.add_le_add_left (hup M hfM) _), ?_⟩
  intro X hx hd
  have sub : X ⊆ M := by
    intro i hi
    by_contra hin
    have hiH : i ∉ H := fun h => Finset.disjoint_left.mp hd hi (Finset.mem_union_left _ h)
    have hiU : i ∉ up g M := fun h => Finset.disjoint_left.mp hd hi (Finset.mem_union_right _ h)
    have hz : g (insert i M) = false := by
      by_contra hn
      exact hiU (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hin, by simpa only [hfM] using hn⟩)
    have hid : Disjoint (insert i M) H := by
      apply Finset.disjoint_left.mpr
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact hiH
      · exact Finset.disjoint_left.mp hdM ha
    have him : insert i M ∈ pool := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hid, hz⟩
    have hm := hmax (insert i M) him
    change (insert i M).card ≤ M.card at hm
    rw [Finset.card_insert_of_notMem hin] at hm
    omega
  have ht := mono M hdM X sub hx
  simp [hfM] at ht

def Budget (g : Finset (Fin n) → Bool) (q : ℝ) : Prop :=
  ∀ X, ((up g X).card : ℝ) + q * ((down g X).card : ℝ) ≤
    if g X = true then 3 * q else 3

/-- At budget three, for every `q > 1` (including the two-deletion
threshold `q = 3/2`), mass greater than nine forces an accepting singleton
or pair outside *every* six coordinates. In particular four disjoint
small blocks can be chosen greedily. -/
theorem small_block_outside_of_mass (g : Finset (Fin n) → Bool) (q : ℝ)
    (hq : 1 < q) (hb : Budget g q) (hzero : g ∅ = false)
    (w : Finset (Fin n) → ℝ) (hw : ∀ X, 0 ≤ w X)
    (hz : ∀ X, g X = false → w X = 0)
    (load : ∀ i : Fin n, (∑ X : Finset (Fin n), if i ∈ X then w X else 0) ≤ 1)
    (H : Finset (Fin n)) (mass : (H.card : ℝ) + 3 < ∑ X, w X) :
    ∃ T : Finset (Fin n), T.card ≤ 2 ∧ g T = true ∧ Disjoint T H := by
  classical
  have hq0 : 0 ≤ q := by linarith
  have three (X : Finset (Fin n)) (hc : 3 ≤ (down g X).card) :
      3 * q ≤ q * ((down g X).card : ℝ) := by
    have hr : (3 : ℝ) ≤ (down g X).card := by exact_mod_cast hc
    simpa only [mul_comm q (3 : ℝ)] using mul_le_mul_of_nonneg_left hr hq0
  have reject (X : Finset (Fin n)) (hx : g X = false) :
      ((up g X).card : ℝ) + q * ((down g X).card : ℝ) ≤ 3 := by
    simpa [hx] using hb X
  have hd (X : Finset (Fin n)) (hx : g X = false) : (down g X).card ≤ 2 := by
    by_contra! h
    have ha : (0 : ℝ) ≤ (up g X).card := by positivity
    linarith [reject X hx, three X (by omega)]
  have hu (X : Finset (Fin n)) (hx : g X = false) : (up g X).card ≤ 3 := by
    have hn : 0 ≤ q * ((down g X).card : ℝ) := mul_nonneg hq0 (by positivity)
    have hc : ((up g X).card : ℝ) ≤ 3 := by linarith [reject X hx]
    exact_mod_cast hc
  have ha (X : Finset (Fin n)) (hx : g X = true) (j : Fin n) (hj : j ∉ X)
      (hf : g (insert j X) = false) : (down g X).card ≤ 2 := by
    have hm : j ∈ up g X := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj, by simp [hf, hx]⟩
    have hp : (0 : ℝ) < (up g X).card := by
      exact_mod_cast (Finset.card_pos.mpr ⟨j, hm⟩ : 0 < (up g X).card)
    have b : ((up g X).card : ℝ) + q * ((down g X).card : ℝ) ≤ 3 * q := by
      simpa [hx] using hb X
    by_contra! h
    linarith [three X (by omega)]
  by_contra hn
  obtain ⟨K, _, hc, hit⟩ := extend_small_transversal g 2 3 hzero hd ha hu H
    (fun T ht hg hdis => hn ⟨T, ht, hg, hdis⟩)
  have bound : (∑ X, w X) ≤ (K.card : ℝ) := calc
    _ ≤ ∑ X : Finset (Fin n), ∑ i ∈ K, (if i ∈ X then w X else 0) := by
      apply Finset.sum_le_sum
      intro X _
      cases he : g X with
      | false => simp [hz X he]
      | true =>
        obtain ⟨i, hi, hiX⟩ : ∃ i ∈ K, i ∈ X := by
          by_contra h
          exact hit X he (Finset.disjoint_left.mpr fun i hX hK => h ⟨i, hK, hX⟩)
        have non (j : Fin n) (_ : j ∈ K) : 0 ≤ (if j ∈ X then w X else 0) := by
          split_ifs
          · exact hw X
          · exact le_rfl
        simpa [hiX] using Finset.single_le_sum non hi
    _ = ∑ i ∈ K, ∑ X : Finset (Fin n), (if i ∈ X then w X else 0) := Finset.sum_comm
    _ ≤ ∑ _i ∈ K, (1 : ℝ) := Finset.sum_le_sum fun i _ => load i
    _ = _ := by simp
  have hkr : (K.card : ℝ) ≤ (H.card : ℝ) + 3 := by exact_mod_cast hc
  exact (not_lt_of_ge (bound.trans hkr)) mass

end NegativeEdgeScreen
```
