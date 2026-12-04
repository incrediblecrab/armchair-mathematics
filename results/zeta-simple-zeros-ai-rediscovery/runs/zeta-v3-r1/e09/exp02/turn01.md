```lean
namespace SpoiledCells

theorem oriented_taylor_energy {F D A G : ℝ → ℝ}
    (hF : ∀ t, HasDerivAt F (D t) t) (hD : ∀ t, HasDerivAt D (A t) t)
    (hA : ∀ t, HasDerivAt A (G t) t) (hG : Continuous G)
    {u : ℝ} (hu : F u = 0) (hd : D u = 0) (ha : A u = 0) (x : ℝ) :
    20 * (F x)^2 ≤ (x-u)^5 * ∫ v in u..x, (G v)^2 := by
  by_cases he : x = u
  · subst x
    simp [hu]
  have hk (t : ℝ) : HasDerivAt (fun v : ℝ => x-v) (-1) t := by
    simpa using (hasDerivAt_const t x).sub (hasDerivAt_id t)
  have hP (t : ℝ) : HasDerivAt
      (fun v => 2 * F v + 2 * ((x-v) * D v) + (x-v)^2 * A v)
      ((x-t)^2 * G t) t := by
    convert (((hF t).const_mul 2).add (((hk t).mul (hD t)).const_mul 2)).add
      (((hk t).pow 2).mul (hA t)) using 1 <;> ring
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
    · rw [intervalIntegral.integral_symm]
      exact mul_nonneg_of_nonpos_of_nonpos (by nlinarith only
        [pow_nonneg (sub_nonneg.mpr h) 5]) (neg_nonpos.mpr
        (intervalIntegral.integral_nonneg h (fun _ _ => sq_nonneg _)))
  rw [hQ] at hs
  have halg (E : ℝ) : (x-u)^5 * (E - (2*c)*(2*F x) + c^2*((x-u)^5/5)) =
      (x-u)^5 * E - 20*(F x)^2 := by
    calc
      _ = (x-u)^5*E - 4*(c*(x-u)^5)*F x + (c*(x-u)^5)^2/5 := by ring
      _ = _ := by rw [hc]; ring
  exact sub_nonneg.mp (halg _ ▸ hs)

end SpoiledCells
```
