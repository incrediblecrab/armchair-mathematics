```lean
namespace FirstZeroDisk

open Metric

theorem remainder_derivative_bound {c : ℂ} {E : ℂ → ℂ}
    (ha : AnalyticOnNhd ℂ E (closedBall c (1 / 8)))
    (hM : ∀ w ∈ closedBall c (1 / 8), ‖E w‖ ≤ 1 / 302400)
    {z : ℂ} (hz : z ∈ closedBall c (1 / 10000)) :
    ‖deriv E z‖ ≤ (1 / 302400 : ℝ) / (1 / 9) := by
  let R : ℝ := 1 / 9
  let M : ℝ := 1 / 302400
  change ‖deriv E z‖ ≤ M / R
  have hr : 0 < R := by norm_num [R]
  have hM0 : 0 ≤ M := by norm_num [M]
  have hsub : closedBall z R ⊆ closedBall c (1 / 8) := by
    intro w hw
    change dist w c ≤ 1 / 8
    change dist z c ≤ 1 / 10000 at hz
    change dist w z ≤ 1 / 9 at hw
    linarith [dist_triangle w z c]
  have hAn : AnalyticOnNhd ℂ E (closedBall z R) := fun w hw => ha w (hsub hw)
  have hd : DifferentiableOn ℂ E (closedBall z R) :=
    fun w hw => (hAn w hw).differentiableAt.differentiableWithinAt
  have hdc : DiffContOnCl ℂ E (ball z R) :=
    ⟨hd.mono ball_subset_closedBall,
      hd.continuousOn.mono (closure_minimal ball_subset_closedBall isClosed_closedBall)⟩
  have hclosed : ∀ w ∈ closedBall z R, ‖E w‖ ≤ M := fun w hw => hM w (hsub hw)
  have hs : ∀ w ∈ sphere z R, ‖E w‖ ≤ M :=
    fun w hw => hclosed w (show dist w z ≤ R from (show dist w z = R from hw).le)
  have hs' : ∀ ⦃w : ℂ⦄, w ∈ sphere z R → ‖E w‖ ≤ M := fun hw => hs _ hw
  first
  | solve | apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le <;> assumption
  | solve | apply Complex.norm_deriv_le <;> assumption
  | have hn (n : ℕ) : ‖iteratedDeriv n E z‖ ≤ (n.factorial : ℝ) * M / R ^ n := by
      first
      | solve | apply Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le <;> assumption
      | exact?
    simpa using hn 1
  | have hn (n : ℕ) : ‖iteratedDeriv n E z‖ ≤ (n.factorial : ℝ) * (M / R ^ n) := by
      exact?
    simpa using hn 1
  | exact?

theorem em_bounds_suffice {c : ℂ} {A E : ℂ → ℂ}
    (hsum : ∀ z, riemannZeta z = A z + E z)
    (hA : ∀ z ∈ closedBall c (1 / 10000), DifferentiableAt ℂ A z)
    (hE : AnalyticOnNhd ℂ E (closedBall c (1 / 8)))
    (hrem : ∀ z ∈ closedBall c (1 / 8), ‖E z‖ ≤ 1 / 302400)
    (hval : ‖A c‖ ≤ 14 / 100000000)
    (hder : ∀ z ∈ closedBall c (1 / 10000), ‖deriv A z - 4 / 5‖ ≤ 212 / 1000) :
    ‖riemannZeta c‖ < 1 / 25000 ∧
      ∀ z ∈ closedBall c (1 / 10000), ‖deriv riemannZeta z - 4 / 5‖ ≤ 2 / 5 := by
  constructor
  · have hc : c ∈ closedBall c (1 / 8) := by simp
    rw [hsum c]
    linarith [norm_add_le (A c) (E c), hrem c hc]
  · intro z hz
    have hz' : z ∈ closedBall c (1 / 8) :=
      (show dist z c ≤ 1 / 10000 from hz).trans (by norm_num)
    have hd : HasDerivAt riemannZeta (deriv A z + deriv E z) z := by
      rw [show riemannZeta = fun w => A w + E w from funext hsum]
      exact (hA z hz).hasDerivAt.fun_add (hE z hz').differentiableAt.hasDerivAt
    rw [hd.deriv, show deriv A z + deriv E z - 4 / 5 =
      (deriv A z - 4 / 5) + deriv E z by ring]
    linarith [norm_add_le (deriv A z - 4 / 5) (deriv E z), hder z hz,
      remainder_derivative_bound hE hrem hz]

end FirstZeroDisk
```
