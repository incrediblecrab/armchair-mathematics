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


namespace GateFaces

noncomputable def pinned {ι : Type*} [Fintype ι] (f : Cube ι → ℝ)
    (s t : Finset ι) : ℝ := by
  classical
  exact ∑ x : Cube ι, if ∀ i ∈ t, x i = false then f x * character s x else 0

private theorem coeff_zero {ι : Type*} [Fintype ι] (f : Cube ι → ℝ)
    {s : Finset ι} (hd : fourierDegree f < s.card) : fourierCoeff f s = 0 := by
  classical
  by_contra hn
  have hm : s ∈ Finset.univ.filter (fun t : Finset ι => fourierCoeff f t ≠ 0) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩
  have hle : s.card ≤
      (Finset.univ.filter (fun t : Finset ι => fourierCoeff f t ≠ 0)).sup Finset.card :=
    Finset.le_sup hm
  exact (not_le_of_gt hd) hle

private theorem twice_pinned {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Cube ι → ℝ) {i : ι} {s t : Finset ι} (hi : i ∉ t) (hs : i ∉ s) :
    2 * pinned f s (insert i t) = pinned f s t + pinned f (insert i s) t := by
  classical
  unfold pinned
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : ∀ k ∈ t, x k = false
  · cases h : x i <;>
      simp [Finset.forall_mem_insert, hx, h, character, hs, sign, two_mul] <;> ring
  · simp [Finset.forall_mem_insert, hx]

theorem pinned_vanish {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) (t : Finset ι) :
    ∀ s : Finset ι, fourierDegree f < s.card → Disjoint s t → pinned f s t = 0 := by
  classical
  induction t using Finset.induction_on with
  | empty =>
      intro s hd _
      have hz := coeff_zero f hd
      change (Fintype.card (Cube ι) : ℝ)⁻¹ * (∑ x, f x * character s x) = 0 at hz
      have hp : (0 : ℝ) < Fintype.card (Cube ι) := by
        exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Cube ι))
      simpa [pinned] using (mul_eq_zero.mp hz).resolve_left (inv_ne_zero hp.ne')
  | @insert i t hi ih =>
      intro s hd hst
      have his : i ∉ s := fun h =>
        Finset.disjoint_left.mp hst h (Finset.mem_insert_self _ _)
      have ht : Disjoint s t := Finset.disjoint_left.mpr fun _ h h' =>
        Finset.disjoint_left.mp hst h (Finset.mem_insert_of_mem h')
      have ht' : Disjoint (insert i s) t := by
        apply Finset.disjoint_left.mpr
        intro k hk hkt
        rcases Finset.mem_insert.mp hk with rfl | hks
        · exact hi hkt
        · exact Finset.disjoint_left.mp ht hks hkt
      have hsub : s ⊆ insert i s := fun _ h => Finset.mem_insert_of_mem h
      have hz := twice_pinned f hi his
      rw [ih s hd ht, ih _ (lt_of_lt_of_le hd (Finset.card_le_card hsub)) ht'] at hz
      linarith

-- Choosing all five-sets of a fixed sign type gives the corresponding
-- homogeneous difference equation used in the certificates.
theorem aggregate_fifth_row {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Cube ι → ℝ) (hd : fourierDegree f ≤ 4)
    (sets : Finset (Finset ι)) (hsets : ∀ s ∈ sets, s.card = 5) :
    ∑ x : Cube ι, ∑ s ∈ sets,
      (if ∀ i ∈ sᶜ, x i = false then f x * character s x else 0) = 0 := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro s hs
  change pinned f s sᶜ = 0
  apply pinned_vanish
  · have := hsets s hs
    omega
  · simp

end GateFaces



end Problem
