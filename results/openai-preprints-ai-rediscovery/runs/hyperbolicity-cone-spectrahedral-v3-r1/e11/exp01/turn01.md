```lean
noncomputable section
open Polynomial

def momQ : List ℝ → Polynomial ℝ
  | [] => 1
  | r :: rs => (X - C r) * momQ rs

theorem momQ_deg_le (rs : List ℝ) : (momQ rs).natDegree ≤ rs.length := by
  induction rs with
  | nil => simp [momQ]
  | cons r rs ih =>
    calc
      _ ≤ (X - C r : Polynomial ℝ).natDegree + (momQ rs).natDegree :=
        Polynomial.natDegree_mul_le
      _ ≤ (r :: rs).length := by simp; omega

theorem mom_square_mod (rs : List ℝ) (b : ℝ) (hp : ∀ r ∈ rs, 0 < r + b) :
    ∃ s D : Polynomial ℝ, (s = 0 ∨ s.natDegree < rs.length) ∧
      s ^ 2 - (X + C b) = momQ rs * D := by
  induction rs with
  | nil => exact ⟨0, -(X + C b), Or.inl rfl, by simp [momQ]⟩
  | cons r rs ih =>
    obtain ⟨s, D, hs, hD⟩ := ih (fun a ha => hp a (List.mem_cons_of_mem _ ha))
    have hr := hp r (List.mem_cons_self ..)
    let Q := momQ rs
    have he : (s.eval r)^2 - (r+b) = Q.eval r * D.eval r := by
      simpa [Q] using congrArg (Polynomial.eval r) hD
    have hc : ∃ c : ℝ, D.eval r + 2*c*s.eval r + c^2*Q.eval r = 0 := by
      by_cases h : Q.eval r = 0
      · have hn : s.eval r ≠ 0 := by
          intro hz
          rw [hz, h] at he
          nlinarith
        refine ⟨-(D.eval r)/(2*s.eval r), ?_⟩
        rw [h]
        field_simp [hn] <;> ring
      · refine ⟨(Real.sqrt (r+b) - s.eval r) / Q.eval r, ?_⟩
        field_simp [h] <;> nlinarith [Real.sq_sqrt hr.le,
          congrArg (fun z : ℝ => z * Q.eval r) he]
    let c := hc.choose
    let B : Polynomial ℝ := D + 2*C c*s + C c^2*Q
    have hdiv : X - C r ∣ B := Polynomial.dvd_iff_isRoot.mpr (by
      simpa [Polynomial.IsRoot, B, c] using hc.choose_spec)
    obtain ⟨T, hT⟩ := hdiv
    refine ⟨s + C c * Q, T, Or.inr ?_, ?_⟩
    · have h1 : s.natDegree ≤ rs.length := by
        rcases hs with h | h
        · simp [h]
        · omega
      have h2 : (C c * Q).natDegree ≤ rs.length := by
        exact (Polynomial.natDegree_mul_le.trans (by simpa [Q] using momQ_deg_le rs))
      exact lt_of_le_of_lt (Polynomial.natDegree_add_le.trans (max_le h1 h2))
        (by simp)
    · calc
        (s + C c * Q)^2 - (X + C b) =
            (s^2 - (X + C b)) + Q*(2*C c*s + C c^2*Q) := by ring
        _ = Q * B := by rw [hD]; dsimp [Q, B]; ring
        _ = momQ (r :: rs) * T := by rw [hT]; dsimp [Q, momQ]; ring

end
```
