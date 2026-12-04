```lean
namespace SpoiledCells

open Set

theorem oriented_taylor_energy {F D A G : ℝ → ℝ}
    (hF : ∀ t, HasDerivAt F (D t) t) (hD : ∀ t, HasDerivAt D (A t) t)
    (hA : ∀ t, HasDerivAt A (G t) t) (hG : Continuous G)
    {u : ℝ} (hu : F u = 0) (hd : D u = 0) (ha : A u = 0) (x : ℝ) :
    20 * (F x)^2 ≤ (x-u)^5 * ∫ v in u..x, (G v)^2 := by
  by_cases he : x = u
  · subst x
    simp [hu]
  have hk (t : ℝ) : HasDerivAt (fun v : ℝ => x-v) (-1) t := by
    have hc : HasDerivAt (fun _ : ℝ => x) 0 t := hasDerivAt_const t x
    have hi : HasDerivAt (fun v : ℝ => v) 1 t := hasDerivAt_id t
    simpa only [Pi.sub_def, zero_sub] using hc.sub hi
  have hP (t : ℝ) : HasDerivAt
      (fun v => 2 * F v + 2 * ((x-v) * D v) + (x-v)^2 * A v)
      ((x-t)^2 * G t) t := by
    convert (((hF t).const_mul 2).add (((hk t).mul (hD t)).const_mul 2)).add
      (((hk t).pow 2).mul (hA t)) using 1 <;> try simp only [Pi.pow_apply]
    all_goals ring
  have hK (t : ℝ) : HasDerivAt (fun v => (-1/5 : ℝ) * (x-v)^5) ((x-t)^4) t := by
    convert (((hk t).pow 5).const_mul (-1/5 : ℝ)) using 1 <;> ring
  have hcont : Continuous (fun v => (x-v)^2 * G v) := by fun_prop
  have hpow : Continuous (fun v : ℝ => (x-v)^4) := by fun_prop
  have hI : (∫ v in u..x, (x-v)^2 * G v) = 2 * F x := by
    simpa [hu, hd, ha] using intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hP t) (hcont.intervalIntegrable u x)
  have hJ : (∫ v in u..x, (x-v)^4) = (x-u)^5/5 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hK t)
      (hpow.intervalIntegrable u x)]
    ring
  let c := 10 * F x / (x-u)^5
  have hc : c * (x-u)^5 = 10 * F x :=
    div_mul_cancel₀ _ (pow_ne_zero _ (sub_ne_zero.mpr he))
  have h₁ : Continuous (fun v => (G v)^2 - (2*c)*((x-v)^2*G v)) := by fun_prop
  have h₂ : Continuous (fun v => (2*c)*((x-v)^2*G v)) := by fun_prop
  have h₃ : Continuous (fun v => c^2*(x-v)^4) := by fun_prop
  have h₄ : Continuous (fun v => (G v)^2) := by fun_prop
  have hQ : (∫ v in u..x, (G v - c*(x-v)^2)^2) =
      (∫ v in u..x, (G v)^2) - (2*c)*(2*F x) + c^2*((x-u)^5/5) := by
    calc
      _ = ∫ v in u..x, ((G v)^2 - (2*c)*((x-v)^2*G v)) + c^2*(x-v)^4 := by
        apply intervalIntegral.integral_congr
        intro v _
        ring
      _ = _ := by
        rw [intervalIntegral.integral_add (h₁.intervalIntegrable _ _) (h₃.intervalIntegrable _ _),
          intervalIntegral.integral_sub (h₄.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hI, hJ]
  have hs : 0 ≤ (x-u)^5 * ∫ v in u..x, (G v - c*(x-v)^2)^2 := by
    rcases le_total u x with h | h
    · exact mul_nonneg (pow_nonneg (sub_nonneg.mpr h) _)
        (intervalIntegral.integral_nonneg h (fun _ _ => sq_nonneg _))
    · have hneg : (x-u)^5 ≤ 0 := calc
        (x-u)^5 = -((u-x)^5) := by ring
        _ ≤ 0 := neg_nonpos.mpr (pow_nonneg (sub_nonneg.mpr h) _)
      rw [intervalIntegral.integral_symm]
      exact mul_nonneg_of_nonpos_of_nonpos hneg (neg_nonpos.mpr
        (intervalIntegral.integral_nonneg h (fun _ _ => sq_nonneg _)))
  have halg (E : ℝ) : (x-u)^5 * (E - (2*c)*(2*F x) + c^2*((x-u)^5/5)) =
      (x-u)^5 * E - 20*(F x)^2 := by
    calc
      _ = (x-u)^5*E - 4*(c*(x-u)^5)*F x + (c*(x-u)^5)^2/5 := by ring
      _ = _ := by rw [hc]; ring
  rw [hQ, halg] at hs
  exact sub_nonneg.mp hs

theorem cheap_cell_interval {F D A G : ℝ → ℝ}
    (hF : ∀ t, HasDerivAt F (D t) t) (hD : ∀ t, HasDerivAt D (A t) t)
    (hA : ∀ t, HasDerivAt A (G t) t) (hG : Continuous G)
    {a b u r B : ℝ} (hu : u ∈ Icc a b)
    (hf : F u = 0) (hd : D u = 0) (ha : A u = 0)
    (hr : 0 < r) (hw : r ≤ b-a) (hB : (∫ v in a..b, (G v)^2) ≤ B) :
    ∃ l : ℝ, a ≤ l ∧ l+r ≤ b ∧ ∀ x ∈ Icc l (l+r), 20*(F x)^2 ≤ B*r^5 := by
  have hG₂ : Continuous (fun v => (G v)^2) := by fun_prop
  have hseg (s t : ℝ) (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) (hlen : t-s ≤ r) :
      (t-s)^5 * (∫ v in s..t, (G v)^2) ≤ B*r^5 := by
    have hm : (∫ v in s..t, (G v)^2) ≤ (∫ v in a..b, (G v)^2) :=
      intervalIntegral.integral_mono_interval hs hst ht
        (Filter.Eventually.of_forall (fun v => sq_nonneg (G v))) (hG₂.intervalIntegrable _ _)
    rw [mul_comm B]
    exact mul_le_mul (pow_le_pow_left₀ (sub_nonneg.mpr hst) hlen 5) (hm.trans hB)
      (intervalIntegral.integral_nonneg hst (fun _ _ => sq_nonneg _)) (pow_nonneg hr.le _)
  let l := max a (u-r)
  have h₁ : a ≤ l := le_max_left _ _
  have h₂ : u-r ≤ l := le_max_right _ _
  have h₃ : l ≤ u := max_le hu.1 (by linarith)
  have h₄ : l ≤ b-r := max_le (by linarith) (by linarith [hu.2])
  refine ⟨l, h₁, by linarith, ?_⟩
  intro x hx
  obtain ⟨hlx, hxr⟩ := hx
  have h := oriented_taylor_energy hF hD hA hG hf hd ha x
  rcases le_total u x with hux | hxu
  · exact h.trans (hseg u x hu.1 hux (by linarith) (by linarith))
  · have hn : (x-u)^5 = -((u-x)^5) := by ring
    rw [hn, intervalIntegral.integral_symm, neg_mul_neg] at h
    exact h.trans (hseg x u (h₁.trans hlx) hxu hu.2 (by linarith))

end SpoiledCells
```
