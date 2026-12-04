```lean
open MeasureTheory

namespace HelicalDyadic

theorem shell_rate {n Z D W m p s K B H α β : ℝ}
    (hn : 0 < n) (hZ : 0 ≤ Z) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hm₀ : 0 ≤ m) (hp₀ : 0 ≤ p) (hs₀ : 0 ≤ s)
    (hD : D ≤ 2*n*Z) (hm : m ≤ B*n^(-β))
    (hp : p ≤ H*n^(-α)) (hs : s ≤ H*n^(-α))
    (hW : W ≤ K*D*m*(p^2+s^2)) :
    W ≤ (4*K*B*H^2)*n^(1-2*α-β)*Z := by
  have hw : p^2+s^2 ≤ 2*(H*n^(-α))^2 := by
    linarith only [pow_le_pow_left₀ hp₀ hp 2, pow_le_pow_left₀ hs₀ hs 2]
  have hexp : n^(1-2*α-β) = n*n^(-β)*(n^(-α))^2 := by
    rw [show 1-2*α-β = (1 + -β) + (-α + -α) by ring,
      Real.rpow_add hn, Real.rpow_add hn, Real.rpow_add hn, Real.rpow_one, pow_two]
  calc
    W ≤ K*D*m*(p^2+s^2) := hW
    _ ≤ K*(2*n*Z)*(B*n^(-β))*(2*(H*n^(-α))^2) := by
      apply mul_le_mul _ hw (add_nonneg (sq_nonneg _) (sq_nonneg _)) (by positivity)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hD hK) hm hm₀ (by positivity)
    _ = _ := by rw [hexp]; ring

theorem divergence_of_spending {n e y : ℕ → ℝ} {c α β : ℝ}
    (hy₀ : ∀ j, 0 ≤ y j) (hy : ¬ Summable y)
    (hb : ∀ j, y j ≤ c*(n j^(1-2*α-β)*e j)) :
    ¬ Summable (fun j => n j^(1-2*α-β)*e j) := by
  intro h
  exact hy (Summable.of_nonneg_of_le hy₀ hb (h.mul_left c))

theorem endpoint_spending {n e : ℕ → ℝ} {α β : ℝ}
    (hn : ∀ j, 1 ≤ n j) (he₀ : ∀ j, 0 ≤ e j) (he : Summable e)
    (hab : 1 ≤ 2*α+β) :
    Summable (fun j => n j^(1-2*α-β)*e j) := by
  apply Summable.of_nonneg_of_le
    (fun j => mul_nonneg (Real.rpow_nonneg (zero_le_one.trans (hn j)) _) (he₀ j)) _ he
  intro j
  have hw : n j^(1-2*α-β) ≤ 1 := calc
    _ ≤ n j^(0:ℝ) := Real.rpow_le_rpow_of_exponent_le (hn j) (by linarith only [hab])
    _ = 1 := Real.rpow_zero _
  exact (mul_le_mul_of_nonneg_right hw (he₀ j)).trans_eq (one_mul _)

end HelicalDyadic

#check MeasureTheory.lintegral_iUnion
#check MeasureTheory.lintegral_tsum
#check MeasureTheory.lintegral_const_mul
#check ENNReal.tsum_const_mul
#check ENNReal.ofReal_tsum_of_nonneg
```
