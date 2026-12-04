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


theorem restriction_shell_elim (p q r t b₀ b₁ b₂ b₃ e₀ e₂ e₄ : ℝ)
    (h₀ : p - b₀ = e₀ + e₂ + e₄)
    (h₁ : q + p - b₁ = 11 * e₀ + 7 * e₂ + 3 * e₄)
    (h₂ : r + q - b₂ = 55 * e₀ + 19 * e₂ - e₄)
    (h₃ : t + r - b₃ = 165 * e₀ + 21 * e₂ - 11 * e₄) :
    -50 * p + 20 * q - 6 * r + t = -77 * b₀ + 27 * b₁ - 7 * b₂ + b₃ := by
  linear_combination -77 * h₀ + 27 * h₁ - 7 * h₂ + h₃

theorem odd12_shell_certificate
    (u v w b₀ b₁ b₂ b₃ b₄ : ℤ)
    (h₀ : u + v + w = 16 * (1 - 2 * b₀))
    (h₁ : 10 * u + 6 * v + 2 * w = 16 * (12 - 2 * b₁))
    (h₂ : 44 * u + 12 * v - 4 * w = 16 * (66 - 2 * b₂))
    (h₃ : 110 * u + 2 * v - 10 * w = 16 * (220 - 2 * b₃))
    (h₄ : 165 * u - 27 * v - 5 * w = 16 * (495 - 2 * b₄))
    (hb₀ : 0 ≤ b₀) (hb₃ : 0 ≤ b₃) (hb₄ : 0 ≤ b₄)
    (p q r t : Fin 12 → ℤ)
    (hr : ∀ i, 0 ≤ r i ∧ r i ≤ b₃) (ht : ∀ i, 0 ≤ t i)
    (hd : ∀ i, -50 * p i + 20 * q i - 6 * r i + t i =
      -77 * b₀ + 27 * b₁ - 7 * b₂ + b₃)
    (hs : ∑ i, t i = 4 * b₄) : u ≤ 35 := by
  by_contra! h
  have H : 1440 * u = 16 * (3310 - 130 * b₀ - 16 * b₃ - 6 * b₄) := by
    linear_combination 65 * h₀ + 8 * h₃ + 3 * h₄
  have hu : u = 36 := by omega
  have hz : b₀ = 0 := by omega
  have hle : b₃ ≤ 4 := by omega
  have casesB : (b₃ = 1 ∧ b₄ = 9) ∨ (b₃ = 4 ∧ b₄ = 1) := by
    interval_cases b₃ <;> omega
  have total {a : ℤ} (ha : ∀ i, a ≤ t i) : 12 * a ≤ 4 * b₄ := by
    have Hs : (∑ _ : Fin 12, a) ≤ ∑ i, t i := Finset.sum_le_sum fun i _ => ha i
    simpa [nsmul_eq_mul, hs] using Hs
  rcases casesB with ⟨hc, he⟩ | ⟨hc, he⟩
  · have ha : b₁ = 3 := by linarith only [h₀, h₁, h₃, hu, hz, hc]
    have hb : b₂ = 9 := by linarith only [h₀, h₂, h₃, hu, hz, hc]
    have hall (i : Fin 12) : 5 ≤ t i := by
      have hk : ∃ k : ℤ, t i = 10 * k + 6 * r i + 19 := by
        refine ⟨5 * p i - 2 * q i, ?_⟩
        linarith only [hd i, ha, hb, hz, hc]
      obtain ⟨k, hk⟩ := hk
      obtain ⟨hlo, hhi⟩ := hr i
      have ht' := ht i
      have hsplit : r i = 0 ∨ r i = 1 := by omega
      rcases hsplit with hh | hh <;> rw [hh] at hk <;> omega
    have := total hall
    omega
  · have ha : b₁ = 4 := by linarith only [h₀, h₁, h₃, hu, hz, hc]
    have hb : b₂ = 13 := by linarith only [h₀, h₂, h₃, hu, hz, hc]
    have hall (i : Fin 12) : 1 ≤ t i := by
      have hk : ∃ k : ℤ, t i = 2 * k + 1 := by
        refine ⟨25 * p i - 10 * q i + 3 * r i + 10, ?_⟩
        linarith only [hd i, ha, hb, hz, hc]
      obtain ⟨k, hk⟩ := hk
      have ht' := ht i
      omega
    have := total hall
    omega



end Problem
