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
      calc
        _ ≤ max s.natDegree (C c * Q).natDegree := Polynomial.natDegree_add_le _ _
        _ ≤ rs.length := max_le h1 h2
        _ < (r :: rs).length := by simp
    · calc
        (s + C c * Q)^2 - (X + C b) =
            (s^2 - (X + C b)) + Q*(2*C c*s + C c^2*Q) := by ring
        _ = Q * B := by rw [hD]; dsimp [Q, B]; ring
        _ = momQ (r :: rs) * T := by rw [hT]; dsimp [Q, momQ]; ring

theorem mom_positive_X (rs : List ℝ) (hd : 0 < rs.length)
    (F : Polynomial ℝ →ₗ[ℝ] ℝ)
    (hpos : ∀ s : Polynomial ℝ, s.natDegree < rs.length → 0 ≤ F (s^2))
    (hann : ∀ D : Polynomial ℝ, (momQ rs * D).natDegree ≤ 2*rs.length →
      F (momQ rs * D) = 0)
    (hr : ∀ r ∈ rs, 0 ≤ r) : 0 ≤ F X := by
  by_contra! h
  let b := -F X / (|F 1| + 1)
  have hb : 0 < b := div_pos (neg_pos.mpr h) (by positivity)
  have he : b * (|F 1| + 1) = -F X := div_mul_cancel₀ _ (by positivity)
  obtain ⟨s, D, hs, hD⟩ := mom_square_mod rs b
    (fun r hmem => add_pos_of_nonneg_of_pos (hr r hmem) hb)
  have hs' : s.natDegree < rs.length := by
    rcases hs with hs | hs
    · simpa [hs] using hd
    · exact hs
  have hdeg : (momQ rs * D).natDegree ≤ 2 * rs.length := by
    rw [← hD]
    apply (Polynomial.natDegree_sub_le _ _).trans
    apply max_le
    · rw [sq]
      exact Polynomial.natDegree_mul_le.trans (by omega)
    · apply (Polynomial.natDegree_add_le _ _).trans
      simp
      omega
  have hz := congrArg F hD
  have hC : C b = b • (1 : Polynomial ℝ) := by simp [Polynomial.smul_eq_C_mul]
  simp only [map_sub, map_add, hC, map_smul, smul_eq_mul, hann D hdeg] at hz
  have hv := hpos s hs'
  nlinarith only [hz, hv, hb, he, mul_le_mul_of_nonneg_left (le_abs_self (F 1)) hb.le]

theorem momQ_eval_zero (rs : List ℝ) (r : ℝ) : (momQ rs).eval r = 0 ↔ r ∈ rs := by
  induction rs with
  | nil => simp [momQ]
  | cons a rs ih => simp [momQ, mul_eq_zero, sub_eq_zero, ih]

theorem mom_isolate (rs : List ℝ) (r : ℝ) (hm : r ∈ rs) :
    ∃ s : Polynomial ℝ, s.natDegree < rs.length ∧ s.eval r ≠ 0 ∧
      ∀ a ∈ rs, a ≠ r → s.eval a = 0 := by
  induction rs with
  | nil => simp at hm
  | cons a rs ih =>
    by_cases ha : a = r
    · subst a
      by_cases h : r ∈ rs
      · obtain ⟨s,hd,hn,hz⟩ := ih h
        refine ⟨s, by simp; omega, hn, ?_⟩
        intro z hmem hne
        exact hz z ((List.mem_cons.mp hmem).resolve_left hne) hne
      · refine ⟨momQ rs, lt_of_le_of_lt (momQ_deg_le _) (by simp),
          fun he => h ((momQ_eval_zero _ _).mp he), ?_⟩
        intro z hmem hne
        exact (momQ_eval_zero _ _).mpr ((List.mem_cons.mp hmem).resolve_left hne)
    · obtain ⟨s,hd,hn,hz⟩ := ih ((List.mem_cons.mp hm).resolve_left (Ne.symm ha))
      refine ⟨(X-C a)*s, ?_, ?_, ?_⟩
      · apply lt_of_le_of_lt Polynomial.natDegree_mul_le
        simp
        omega
      · simp [sub_ne_zero.mpr (Ne.symm ha), hn]
      · intro z hmem hne
        rcases List.mem_cons.mp hmem with he | he
        · simp [he]
        · simp [hz z he hne]

#check Polynomial.aeval_def
#check Polynomial.aeval_algHom_apply
#check Polynomial.aeval_C
#check Polynomial.aeval_X
#check Finset.mul_sum
#check Submodule.mem_span_range_iff_exists_fun
#check LinearMap.mulLeft
#check Polynomial.natDegree_X_mul
#check Polynomial.natDegree_pow_le
#check List.sum_nonpos
#check List.sum_neg_iff_of_nonpos

end
```
