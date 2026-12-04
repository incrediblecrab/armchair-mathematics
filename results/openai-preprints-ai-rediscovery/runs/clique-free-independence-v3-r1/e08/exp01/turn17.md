```lean
namespace RectangleOverlay

open Classical
open scoped BigOperators
open Problem.BernoulliDeletion

variable {V : Type*} [DecidableEq V]

private theorem retain_pattern (L : List V) (hn : L.Nodup)
    (A S : Finset V) (p : ℝ) :
    sample L (fun U => if A ⊆ U then (1 : ℝ) else 0) S p =
      if A ⊆ S then p ^ (L.toFinset ∩ A).card else 0 := by
  induction L generalizing S with
  | nil => simp [sample]
  | cons v L ih =>
    obtain ⟨hv, hn'⟩ := List.nodup_cons.mp hn
    rw [sample, ih hn', ih hn']
    by_cases h : A ⊆ S
    · by_cases ha : v ∈ A
      · have he : ¬ A ⊆ S.erase v := fun hs =>
          (Finset.mem_erase.mp (hs ha)).1 rfl
        have hi : (v :: L).toFinset ∩ A = insert v (L.toFinset ∩ A) := by
          ext x
          by_cases hx : x = v <;> simp [hx, ha]
        have hv' : v ∉ L.toFinset ∩ A := by simp [hv]
        simp [h, he, hi, Finset.card_insert_of_notMem hv', pow_succ, mul_comm]
      · have he : A ⊆ S.erase v := fun x hx =>
          Finset.mem_erase.mpr ⟨fun e => ha (e ▸ hx), h hx⟩
        have hi : (v :: L).toFinset ∩ A = L.toFinset ∩ A := by
          ext x
          by_cases hx : x = v <;> simp [hx, ha]
        simp only [h, he, ite_true, hi]
        ring
    · have he : ¬ A ⊆ S.erase v := fun hs => h (hs.trans (Finset.erase_subset _ _))
      simp [h, he]

private theorem sample_linear_family {I : Type*} [Fintype I] (L : List V)
    (f : I → Finset V → ℝ) (w : I → ℝ) (S : Finset V) (p : ℝ) :
    sample L (fun U => ∑ i, w i * f i U) S p =
      ∑ i, w i * sample L (f i) S p := by
  induction L generalizing S with
  | nil => rfl
  | cons v L ih =>
    simp only [sample, ih, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring

private theorem realize_sample (L : List V) (f : Finset V → ℝ) (S : Finset V)
    (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    ∃ U ⊆ S, sample L f S p ≤ f U := by
  induction L generalizing S with
  | nil => exact ⟨S, Finset.Subset.rfl, le_rfl⟩
  | cons v L ih =>
    obtain ⟨U, hU, hu⟩ := ih S
    obtain ⟨T, hT, ht⟩ := ih (S.erase v)
    rw [sample]
    by_cases h : sample L f S p ≤ sample L f (S.erase v) p
    · refine ⟨T, hT.trans (Finset.erase_subset _ _), ?_⟩
      nlinarith only [ht, mul_nonneg hp (sub_nonneg.mpr h)]
    · refine ⟨U, hU, ?_⟩
      nlinarith only [hu, mul_nonneg (sub_nonneg.mpr hp') (sub_nonneg.mpr (le_of_not_ge h))]

-- Signed coefficients allow simultaneous vertex rewards, edge penalties
-- and triangle penalties, without any independence assumptions on motifs.
theorem pattern_alteration [Fintype V] {I : Type*} [Fintype I]
    (A : I → Finset V) (w : I → ℝ) (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    ∃ U : Finset V, (∑ i, w i * p^(A i).card) ≤
      ∑ i, w i * (if A i ⊆ U then (1 : ℝ) else 0) := by
  classical
  let L : List V := (Finset.univ : Finset V).toList
  have hn : L.Nodup := Finset.nodup_toList _
  let f (i : I) (S : Finset V) : ℝ := if A i ⊆ S then 1 else 0
  obtain ⟨U, _, hu⟩ := realize_sample L (fun S => ∑ i, w i * f i S)
    Finset.univ p hp hp'
  refine ⟨U, ?_⟩
  rw [sample_linear_family] at hu
  have hi (i : I) : sample L (f i) Finset.univ p = p^(A i).card := by
    simpa [f, L] using retain_pattern L hn (A i) Finset.univ p
  simpa only [hi, f] using hu

end RectangleOverlay
```
