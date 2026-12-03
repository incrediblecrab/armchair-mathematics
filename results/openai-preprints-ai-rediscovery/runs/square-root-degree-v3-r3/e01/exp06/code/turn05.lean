import Mathlib

open scoped BigOperators

namespace Problem

abbrev Cube (ι : Type*) := ι → Bool

def sign (b : Bool) : ℝ := if b then -1 else 1

noncomputable def average {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  (Fintype.card α : ℝ)⁻¹ * ∑ x, f x

noncomputable def character {ι : Type*} (s : Finset ι) (x : Cube ι) : ℝ :=
  ∏ i ∈ s, sign (x i)

noncomputable def fourierCoeff {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) (s : Finset ι) : ℝ := by
  classical
  exact average (fun x => f x * character s x)

noncomputable def fourierDegree {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun s : Finset ι => fourierCoeff f s ≠ 0)).sup Finset.card

def IsBoolean {α : Type*} (f : α → ℝ) : Prop :=
  ∀ x, f x = -1 ∨ f x = 1

noncomputable def singletonSum {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) : ℝ :=
  ∑ i, fourierCoeff f {i}

def P : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, ∀ f : Cube (Fin n) → ℝ, IsBoolean f →
    singletonSum f ≤ C * Real.sqrt (fourierDegree f)


private theorem quarterSupersetCount {α : Type*} [DecidableEq α]
    (u s : Finset α) (i : ℕ) (hs : s ⊆ u) (hi : s.card ≤ i) :
    ((u.powersetCard i).filter (fun t => s ⊆ t)).card =
      (u.card - s.card).choose (i - s.card) := by
  classical
  calc
    _ = ((u \ s).powersetCard (i - s.card)).card := by
      refine Finset.card_bij (fun t _ => t \ s) ?_ ?_ ?_
      · intro t ht
        obtain ⟨ht, hst⟩ := Finset.mem_filter.mp ht
        obtain ⟨htu, hti⟩ := Finset.mem_powersetCard.mp ht
        apply Finset.mem_powersetCard.mpr
        constructor
        · intro x hx
          obtain ⟨hxt, hxs⟩ := Finset.mem_sdiff.mp hx
          exact Finset.mem_sdiff.mpr ⟨htu hxt, hxs⟩
        · rw [Finset.card_sdiff_of_subset hst, hti]
      · intro t ht v hv he
        have hst := (Finset.mem_filter.mp ht).2
        have hsv := (Finset.mem_filter.mp hv).2
        ext x
        by_cases hx : x ∈ s
        · exact iff_of_true (hst hx) (hsv hx)
        · have hh : x ∈ t \ s ↔ x ∈ v \ s := by rw [he]
          simpa [hx] using hh
      · intro t ht
        obtain ⟨htu, htc⟩ := Finset.mem_powersetCard.mp ht
        have hd : Disjoint t s := by
          apply Finset.disjoint_left.mpr
          intro x hx
          exact (Finset.mem_sdiff.mp (htu hx)).2
        refine ⟨t ∪ s, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
        · intro x hx
          rcases Finset.mem_union.mp hx with hx | hx
          · exact (Finset.mem_sdiff.mp (htu hx)).1
          · exact hs hx
        · rw [Finset.card_union_of_disjoint hd, htc] <;> omega
        · intro x hx
          exact Finset.mem_union.mpr (Or.inr hx)
        · ext x
          by_cases hx : x ∈ t
          · have hn := (Finset.mem_sdiff.mp (htu hx)).2
            simp [hx, hn]
          · simp [hx]
    _ = _ := by rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset hs]

private theorem quarterRawSlice {α : Type*} [DecidableEq α] (u : Finset α)
    (i a : ℕ) (hai : a ≤ i) (f : Finset α → ℝ) :
    (∑ t ∈ u.powersetCard i, ∑ s ∈ t.powersetCard a, f s) =
      ((u.card - a).choose (i - a) : ℝ) * ∑ s ∈ u.powersetCard a, f s := by
  classical
  calc
    _ = ∑ t ∈ u.powersetCard i, ∑ s ∈ u.powersetCard a,
        if s ⊆ t then f s else 0 := by
      refine Finset.sum_congr rfl ?_
      intro t ht
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext s
      simp only [Finset.mem_filter, Finset.mem_powersetCard]
      have htu := (Finset.mem_powersetCard.mp ht).1
      constructor
      · rintro ⟨hst, hc⟩
        exact ⟨⟨fun _ hx => htu (hst hx), hc⟩, hst⟩
      · rintro ⟨⟨_, hc⟩, hst⟩
        exact ⟨hst, hc⟩
    _ = ∑ s ∈ u.powersetCard a, ∑ t ∈ u.powersetCard i,
        if s ⊆ t then f s else 0 := Finset.sum_comm
    _ = _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro s hs
      obtain ⟨hsu, hsa⟩ := Finset.mem_powersetCard.mp hs
      have hsi : s.card ≤ i := by omega
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
        quarterSupersetCount u s i hsu hsi, hsa]

noncomputable def quarterSliceAvg {α : Type*} [DecidableEq α]
    (u : Finset α) (i : ℕ) (f : Finset α → ℝ) : ℝ :=
  (∑ t ∈ u.powersetCard i, f t) / (u.card.choose i : ℝ)

theorem quarterSliceAvg_homogeneous {α : Type*} [DecidableEq α]
    (u : Finset α) (i a : ℕ) (hi : i ≤ u.card) (f : Finset α → ℝ) :
    quarterSliceAvg u i (fun t => ∑ s ∈ t.powersetCard a, f s) =
      (i.choose a : ℝ) * quarterSliceAvg u a f := by
  classical
  by_cases hai : a ≤ i
  · have hone : (∑ t ∈ u.powersetCard i, ∑ s ∈ t.powersetCard a, (1 : ℝ)) =
          (u.card.choose i : ℝ) * (i.choose a : ℝ) := by
      calc
        _ = ∑ t ∈ u.powersetCard i, (i.choose a : ℝ) := by
          refine Finset.sum_congr rfl ?_
          intro t ht
          simp [Finset.card_powersetCard, (Finset.mem_powersetCard.mp ht).2]
        _ = _ := by simp [Finset.card_powersetCard, nsmul_eq_mul]
    have he : (u.card.choose i : ℝ) * (i.choose a : ℝ) =
          ((u.card - a).choose (i - a) : ℝ) * (u.card.choose a : ℝ) := by
      rw [← hone]
      simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_powersetCard]
        using quarterRawSlice u i a hai (fun _ => (1 : ℝ))
    have hi0 : (u.card.choose i : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hi).ne'
    have ha0 : (u.card.choose a : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (hai.trans hi)).ne'
    unfold quarterSliceAvg
    rw [quarterRawSlice u i a hai f, ← mul_div_assoc, div_eq_div_iff hi0 ha0]
    linear_combination -(∑ s ∈ u.powersetCard a, f s) * he
  · have hlt : i < a := by omega
    have hz : (∑ t ∈ u.powersetCard i, ∑ s ∈ t.powersetCard a, f s) = 0 := by
      apply Finset.sum_eq_zero
      intro t ht
      have hem : t.powersetCard a = ∅ := by
        apply Finset.card_eq_zero.mp
        rw [Finset.card_powersetCard, (Finset.mem_powersetCard.mp ht).2]
        exact Nat.choose_eq_zero_of_lt hlt
      rw [hem, Finset.sum_empty]
    simp [quarterSliceAvg, hz, Nat.choose_eq_zero_of_lt hlt]

private theorem quarterSliceSum {α β : Type*} [DecidableEq α]
    (u : Finset α) (i : ℕ) (v : Finset β) (f : β → Finset α → ℝ) :
    quarterSliceAvg u i (fun t => ∑ b ∈ v, f b t) =
      ∑ b ∈ v, quarterSliceAvg u i (f b) := by
  classical
  simp only [quarterSliceAvg, div_eq_mul_inv, Finset.sum_mul]
  exact Finset.sum_comm

private theorem quarterSliceMul {α : Type*} [DecidableEq α]
    (u : Finset α) (i : ℕ) (c : ℝ) (f : Finset α → ℝ) :
    quarterSliceAvg u i (fun t => c * f t) = c * quarterSliceAvg u i f := by
  unfold quarterSliceAvg
  rw [← Finset.mul_sum, mul_div_assoc]

theorem quarterSlicePair {α β : Type*} [DecidableEq α] [DecidableEq β]
    (u : Finset α) (v : Finset β) (i j a b : ℕ) (hi : i ≤ u.card) (hj : j ≤ v.card)
    (f : Finset α → Finset β → ℝ) :
    quarterSliceAvg u i (fun x => quarterSliceAvg v j (fun y =>
      ∑ s ∈ x.powersetCard a, ∑ t ∈ y.powersetCard b, f s t)) =
    (i.choose a : ℝ) * (j.choose b : ℝ) *
      quarterSliceAvg u a (fun s => quarterSliceAvg v b (f s)) := by
  classical
  have step (x : Finset α) :
      quarterSliceAvg v j (fun y =>
        ∑ s ∈ x.powersetCard a, ∑ t ∈ y.powersetCard b, f s t) =
      (j.choose b : ℝ) * ∑ s ∈ x.powersetCard a, quarterSliceAvg v b (f s) := by
    rw [quarterSliceSum, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro s _
    exact quarterSliceAvg_homogeneous v j b hj (f s)
  simp_rw [step]
  rw [quarterSliceMul, quarterSliceAvg_homogeneous u i a hi]
  ring

theorem quarterSliceAvg_bounds {α : Type*} [DecidableEq α] (u : Finset α) (i : ℕ)
    (hi : i ≤ u.card) (f : Finset α → ℝ)
    (h : ∀ t ∈ u.powersetCard i, 0 ≤ f t ∧ f t ≤ 1) :
    0 ≤ quarterSliceAvg u i f ∧ quarterSliceAvg u i f ≤ 1 := by
  classical
  have hp : 0 < (u.card.choose i : ℝ) := by exact_mod_cast Nat.choose_pos hi
  unfold quarterSliceAvg
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun t ht => (h t ht).1) hp.le
  · apply (div_le_iff₀ hp).mpr
    calc
      _ ≤ ∑ t ∈ u.powersetCard i, (1 : ℝ) := Finset.sum_le_sum fun t ht => (h t ht).2
      _ = _ := by simp [Finset.card_powersetCard]



end Problem
