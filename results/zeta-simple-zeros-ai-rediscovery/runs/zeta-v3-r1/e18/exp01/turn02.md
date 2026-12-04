```lean
namespace LevelCharging

noncomputable section

def edge (u a b : ℝ) : ℕ :=
  if (a < u ∧ u < b) ∨ (b < u ∧ u < a) then 1 else 0

def mark (y a : ℝ) : ℕ :=
  if 0 ≤ a ∧ a ≤ y then 1 else 0

theorem edge_charge {y : ℝ} (hy : 0 < y) (a b : ℝ) :
    edge y a b ≤ edge 0 a b + mark y a + mark y b := by
  have rising {p q : ℝ} (hp : p < y) (hq : y < q) :
      1 ≤ edge 0 p q + mark y p := by
    by_cases hn : p < 0
    · have hc : (p < 0 ∧ 0 < q) ∨ (q < 0 ∧ 0 < p) := Or.inl ⟨hn, hy.trans hq⟩
      rw [show edge 0 p q = 1 from if_pos hc]
      omega
    · have hm : 0 ≤ p ∧ p ≤ y := ⟨le_of_not_gt hn, hp.le⟩
      rw [show mark y p = 1 from if_pos hm]
      omega
  by_cases hc : (a < y ∧ y < b) ∨ (b < y ∧ y < a)
  · rw [show edge y a b = 1 from if_pos hc]
    rcases hc with ⟨ha, hb⟩ | ⟨hb, ha⟩
    · have h := rising ha hb
      omega
    · have h := rising hb ha
      have he : edge 0 b a = edge 0 a b := by simp only [edge, or_comm]
      rw [he] at h
      omega
  · rw [show edge y a b = 0 from if_neg hc]
    exact Nat.zero_le _

def crossings (a : ℕ → ℝ) (u : ℝ) (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, edge u (a i) (a (i + 1))

def interiorMarks (a : ℕ → ℝ) (y : ℝ) (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, mark y (a (i + 1))

private theorem crossings_succ (a : ℕ → ℝ) (u : ℝ) (n : ℕ) :
    crossings a u (n + 1) = crossings a u n + edge u (a n) (a (n + 1)) := by
  simp only [crossings, Finset.sum_range_succ]

private theorem interiorMarks_succ (a : ℕ → ℝ) (y : ℝ) (n : ℕ) :
    interiorMarks a y (n + 1) = interiorMarks a y n + mark y (a (n + 1)) := by
  simp only [interiorMarks, Finset.sum_range_succ]

theorem charging_with_endpoints (a : ℕ → ℝ) {y : ℝ} (hy : 0 < y) (n : ℕ) :
    crossings a y (n + 1) ≤ crossings a 0 (n + 1) + 2 * interiorMarks a y n +
      mark y (a 0) + mark y (a (n + 1)) := by
  induction n with
  | zero =>
    simpa [crossings, interiorMarks] using edge_charge hy (a 0) (a 1)
  | succ n ih =>
    rw [crossings_succ a y (n + 1), crossings_succ a 0 (n + 1), interiorMarks_succ]
    have h := edge_charge hy (a (n + 1)) (a (n + 1 + 1))
    omega

theorem finite_charging (a : ℕ → ℝ) {y : ℝ} (hy : 0 < y) (n : ℕ) :
    crossings a y (n + 1) ≤ crossings a 0 (n + 1) + 2 * interiorMarks a y n + 2 := by
  have hm (x : ℝ) : mark y x ≤ 1 := by
    unfold mark
    split <;> decide
  have h := charging_with_endpoints a hy n
  have hL := hm (a 0)
  have hR := hm (a (n + 1))
  omega

theorem edge_iff_unique_regular {f : ℝ → ℝ} {l r u : ℝ} (hlr : l ≤ r)
    (hc : ContinuousOn f (Icc l r))
    (hm : StrictMonoOn f (Icc l r) ∨ StrictAntiOn f (Icc l r))
    (hd : ∀ x ∈ Ioo l r, deriv f x ≠ 0) :
    edge u (f l) (f r) = 1 ↔
      ∃! x : ℝ, x ∈ Ioo l r ∧ f x = u ∧ deriv f x ≠ 0 := by
  have hl : l ∈ Icc l r := ⟨le_rfl, hlr⟩
  have hr : r ∈ Icc l r := ⟨hlr, le_rfl⟩
  constructor
  · intro he
    have hs : (f l < u ∧ u < f r) ∨ (f r < u ∧ u < f l) := by
      by_contra hn
      simp [edge, hn] at he
    have hv : u ∈ f '' Icc l r := by
      rcases hs with h | h
      · exact intermediate_value_Icc hlr hc ⟨h.1.le, h.2.le⟩
      · exact intermediate_value_Icc' hlr hc ⟨h.1.le, h.2.le⟩
    obtain ⟨x, hx, hu⟩ := hv
    have hL : f l ≠ u := hs.elim (fun h => h.1.ne) (fun h => h.2.ne')
    have hR : f r ≠ u := hs.elim (fun h => h.2.ne') (fun h => h.1.ne)
    have hxi : x ∈ Ioo l r :=
      ⟨lt_of_le_of_ne hx.1 (fun e => hL ((congrArg f e).trans hu)),
       lt_of_le_of_ne hx.2 (fun e => hR ((congrArg f e.symm).trans hu))⟩
    refine ⟨x, ⟨hxi, hu, hd x hxi⟩, ?_⟩
    rintro z ⟨hz, hzu, _⟩
    have hinj : InjOn f (Icc l r) := hm.elim (fun h => h.injOn) (fun h => h.injOn)
    exact hinj ⟨hz.1.le, hz.2.le⟩ hx (hzu.trans hu.symm)
  · rintro ⟨x, ⟨hx, hxu, _⟩, _⟩
    have hx' : x ∈ Icc l r := ⟨hx.1.le, hx.2.le⟩
    subst u
    apply if_pos
    rcases hm with hm | hm
    · exact Or.inl ⟨hm hl hx' hx.1, hm hx' hr hx.2⟩
    · exact Or.inr ⟨hm hx' hr hx.2, hm hl hx' hx.1⟩

end
end LevelCharging
```
