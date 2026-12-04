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


def profile13Inc (A : Finset (Finset (Fin 13))) (i : Fin 13) : ℕ :=
  ∑ s ∈ A, if i ∈ s then 1 else 0

theorem profile13Inc_sum (A : Finset (Finset (Fin 13))) (k : ℕ)
    (hk : ∀ s ∈ A, s.card = k) :
    ∑ i, profile13Inc A i = A.card * k := by
  classical
  unfold profile13Inc
  rw [Finset.sum_comm]
  calc
    _ = ∑ _s ∈ A, k := by
      apply Finset.sum_congr rfl
      intro s hs
      simpa [Finset.sum_boole] using hk s hs
    _ = _ := by simp

theorem profile13Inc_bounds (A : Finset (Finset (Fin 13))) (i : Fin 13) :
    profile13Inc A i ≤ A.card ∧
      ((∀ s ∈ A, s.card = 1) → profile13Inc A i ≤ 1) := by
  classical
  have he : profile13Inc A i = (A.filter (fun s => i ∈ s)).card := by
    simp [profile13Inc, Finset.sum_boole]
  rw [he]
  refine ⟨Finset.card_le_card (Finset.filter_subset _ _), ?_⟩
  intro hk
  have hsub : A.filter (fun s => i ∈ s) ⊆ ({{i}} : Finset (Finset (Fin 13))) := by
    intro s hs
    obtain ⟨hsA, hi⟩ := Finset.mem_filter.mp hs
    obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp (hk s hsA)
    have hij : i = j := by simpa using hi
    simp [hij]
  simpa using Finset.card_le_card hsub

theorem profile13_walsh_obstruction (a b c d : Fin 13 → ℕ)
    (ha : ∀ i, a i ≤ 1) (hd : ∀ i, d i ≤ 10)
    (hA : ∑ i, a i = 3) (hB : ∑ i, b i = 24) (hD : ∑ i, d i = 40) :
    ¬ ∀ i, ∃ u v w : ℝ,
      (a i : ℝ) = u + v + w ∧
      (b i : ℝ) + a i - 3 = 12*u + 8*v + 4*w ∧
      (c i : ℝ) + b i - 12 = 66*u + 26*v + 2*w ∧
      (d i : ℝ) + c i - 10 = 220*u + 40*v - 12*w := by
  intro hfit
  have hpoint (i : Fin 13) : 12 + 12 * a i ≤ d i + 6 * b i := by
    obtain ⟨u,v,w,h0,h1,h2,h3⟩ := hfit i
    have hr : (d i : ℝ) + 27 * b i = 19 + 7 * c i + 77 * a i := by
      linarith only [h0,h1,h2,h3]
    have hn : d i + 27 * b i = 19 + 7 * c i + 77 * a i := by
      exact_mod_cast hr
    have hda := hd i
    have haa := ha i
    by_cases h : a i = 0
    · by_cases hb : 2 ≤ b i
      · omega
      · have hb' : b i = 1 := by omega
        have hc : 2 ≤ c i := by omega
        omega
    · have hb : 4 ≤ b i := by omega
      omega
  have hsum : ∑ i, (12 + 12 * a i) ≤ ∑ i, (d i + 6 * b i) :=
    Finset.sum_le_sum (fun i _ => hpoint i)
  norm_num [Finset.sum_add_distrib, ← Finset.mul_sum, hA, hB, hD] at hsum



end Problem
