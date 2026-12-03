```lean
open Complex Set

local notation "σ" => (starRingEnd ℂ)

theorem nontrivialZerosUpTo_reflection {T : ℝ} {ρ : ℂ}
    (hρ : ρ ∈ nontrivialZerosUpTo T) :
    1 - σ ρ ∈ nontrivialZerosUpTo T := by
  obtain ⟨⟨hzρ, hr, hr'⟩, hi, hi'⟩ := hρ
  have hc : riemannZeta (σ ρ) = 0 := by
    first
    | simpa using congrArg σ hzρ
    | have he : σ (riemannZeta (σ ρ)) = riemannZeta ρ := by simp
      simpa [hzρ] using congrArg σ he
  have hn (n : ℕ) : σ ρ ≠ -(n : ℂ) := by
    intro en
    have er := congrArg Complex.re en
    simp at er
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have h1 : σ ρ ≠ 1 := by
    intro en
    have er := congrArg Complex.re en
    simp at er
    linarith
  have hz : riemannZeta (1 - σ ρ) = 0 := by
    rw [riemannZeta_one_sub]
    · simp [hc, hzρ]
    all_goals first | exact hn | exact h1
  refine ⟨⟨hz, ?_, ?_⟩, ?_, ?_⟩
  · simp only [Complex.sub_re, Complex.one_re, Complex.conj_re]
    linarith
  · simp only [Complex.sub_re, Complex.one_re, Complex.conj_re]
    linarith
  · simpa using hi
  · simpa using hi'
```
