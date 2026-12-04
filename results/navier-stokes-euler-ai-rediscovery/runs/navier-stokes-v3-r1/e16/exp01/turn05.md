```lean
open MeasureTheory Set
open scoped Interval

namespace MildCertificate.Gaussian

noncomputable section

def cut (N i : ℕ) : ℝ :=
  -Real.log (((N : ℝ) - i) / N) / 5

theorem exp_cut {N i : ℕ} (hi : i < N) :
    Real.exp (-5 * cut N i) = ((N : ℝ) - i) / N := by
  have hi' : (i : ℝ) < N := by exact_mod_cast hi
  have hN : (0 : ℝ) < N := lt_of_le_of_lt (by positivity : 0 ≤ (i : ℝ)) hi'
  unfold cut
  rw [show (-5 : ℝ) * (-Real.log (((N : ℝ) - i) / N) / 5) =
    Real.log (((N : ℝ) - i) / N) by ring]
  exact Real.exp_log (div_pos (sub_pos.mpr hi') hN)

theorem cut_zero {N : ℕ} (hN : 0 < N) : cut N 0 = 0 := by
  have h : (0 : ℝ) < N := by exact_mod_cast hN
  simp [cut, h.ne']

theorem cut_lt {N i j : ℕ} (hij : i < j) (hj : j < N) : cut N i < cut N j := by
  have hij' : (i : ℝ) < j := by exact_mod_cast hij
  have hj' : (j : ℝ) < N := by exact_mod_cast hj
  have hn : (0 : ℝ) < N := lt_of_le_of_lt (by positivity : 0 ≤ (j : ℝ)) hj'
  have h : Real.exp (-5 * cut N j) < Real.exp (-5 * cut N i) := by
    rw [exp_cut hj, exp_cut (hij.trans hj)]
    exact (div_lt_div_iff_of_pos_right hn).2 (by linarith)
  linarith only [Real.exp_lt_exp.mp h]

theorem time_mass (a b : ℝ) :
    (∫ t in a..b, Real.exp (-5 * t)) =
      (Real.exp (-5 * a) - Real.exp (-5 * b)) / 5 := by
  let F (t : ℝ) := Real.exp (-5 * t) / (-5)
  have hF (t : ℝ) : HasDerivAt F (Real.exp (-5 * t)) t := by
    have h := (((hasDerivAt_id t).const_mul (-5 : ℝ)).exp).div_const (-5)
    change HasDerivAt F _ t at h
    convert h using 1 <;> simp [id] <;> ring
  have hI : (∫ t in a..b, Real.exp (-5 * t)) = F b - F a := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · exact fun t _ => hF t
    · exact (show Continuous (fun t : ℝ => Real.exp (-5 * t)) by fun_prop).intervalIntegrable a b
  rw [hI]
  dsimp [F]
  ring

theorem slab_time_mass {N i : ℕ} (hi : i + 1 < N) :
    (∫ t in cut N i..cut N (i+1), Real.exp (-5 * t)) = 1 / (5 * (N : ℝ)) := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  rw [time_mass, exp_cut (by omega : i < N), exp_cut hi]
  push_cast
  field_simp [hN] <;> ring

theorem last_slab_time_mass_le (i : ℕ) (T : ℝ) :
    (∫ t in cut (i+1) i..T, Real.exp (-5 * t)) ≤ 1 / (5 * ((i+1 : ℕ) : ℝ)) := calc
  _ ≤ Real.exp (-5 * cut (i+1) i) / 5 := by
    rw [time_mass]
    linarith only [Real.exp_pos (-5 * T)]
  _ = _ := by
    rw [exp_cut (Nat.lt_succ_self i)]
    push_cast
    field_simp [show (i : ℝ) + 1 ≠ 0 by positivity] <;> ring

private theorem positive_power_deriv {x : ℝ} (hx : 0 < x) (p : ℝ) :
    HasDerivAt (fun z : ℝ => z ^ p) (p * x ^ (p - 1)) x := by
  first
  | exact Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  | apply Real.hasDerivAt_rpow_const <;> first | exact Or.inl hx.ne' | exact hx.ne' | exact hx
  | simpa [mul_comm] using
      (Real.hasDerivAt_rpow_const (x := x) (p := p) (Or.inl hx.ne'))

theorem heat_time_mass {ν T : ℝ} (hν : 0 < ν) (hT : 0 ≤ T) :
    (∫ t in (0 : ℝ)..T, (1 + 4*ν*t) ^ (-(17 : ℝ)/2)) =
      (1 - (1 + 4*ν*T) ^ (-(15 : ℝ)/2)) / (30*ν) := by
  let F (t : ℝ) := (1 + 4*ν*t) ^ (-(15 : ℝ)/2) / (-(30*ν))
  have hb (t : ℝ) : HasDerivAt (fun s : ℝ => 1 + 4*ν*s) (4*ν) t := by
    simpa [id] using (hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id t).const_mul (4*ν))
  have hpos (t : ℝ) (ht : 0 ≤ t) : 0 < 1 + 4*ν*t := by positivity
  have ht0 {t : ℝ} (ht : t ∈ uIcc 0 T) : 0 ≤ t := by
    rw [uIcc_of_le hT] at ht
    exact ht.1
  have hF (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt F ((1 + 4*ν*t) ^ (-(17 : ℝ)/2)) t := by
    have h := ((positive_power_deriv (hpos t ht) (-(15 : ℝ)/2)).comp t (hb t)).div_const (-(30*ν))
    change HasDerivAt F _ t at h
    convert h using 1
    rw [show (-(15 : ℝ)/2) - 1 = -(17 : ℝ)/2 by norm_num]
    field_simp [hν.ne'] <;> ring
  have hc : ContinuousOn (fun t : ℝ => (1 + 4*ν*t) ^ (-(17 : ℝ)/2)) (uIcc 0 T) := by
    intro t ht
    exact ((positive_power_deriv (hpos t (ht0 ht)) (-(17 : ℝ)/2)).comp t (hb t)).continuousAt.continuousWithinAt
  have hI : (∫ t in (0 : ℝ)..T, (1 + 4*ν*t) ^ (-(17 : ℝ)/2)) = F T - F 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · exact fun t ht => hF t (ht0 ht)
    · first | exact hc.intervalIntegrable | exact hc.intervalIntegrable _
  rw [hI]
  simp only [F, mul_zero, add_zero, Real.one_rpow]
  field_simp [hν.ne'] <;> ring

theorem heat_time_mass_le {ν T : ℝ} (hν : 0 < ν) (hT : 0 ≤ T) :
    (∫ t in (0 : ℝ)..T, (1 + 4*ν*t) ^ (-(17 : ℝ)/2)) ≤ 1 / (30*ν) := by
  rw [heat_time_mass hν hT]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h := Real.rpow_nonneg (by positivity : 0 ≤ 1 + 4*ν*T) (-(15 : ℝ)/2)
  linarith only [h]

theorem gaussian_certificate_caps {N : ℕ} (hN : 0 < N) {K A G D ε W : ℝ}
    (hK : 0 < K) (hD : 0 < D)
    (hcount : (8*K*(|A|*G))^5 ≤ 5*(N : ℝ))
    (hslab : W^5 ≤ (|A|*G)^5 / (5*(N : ℝ)))
    (hε : |ε| ≤ 1 / (8*K*D*2^N)) :
    K*W ≤ 1/8 ∧ K*((|ε|*D)*2^N) ≤ 1/8 := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hpow : (8*K*W)^5 ≤ 1 := calc
    _ = (8*K)^5 * W^5 := mul_pow _ _ _
    _ ≤ (8*K)^5 * ((|A|*G)^5 / (5*(N : ℝ))) :=
      mul_le_mul_of_nonneg_left hslab (by positivity)
    _ = (8*K*(|A|*G))^5 / (5*(N : ℝ)) := by rw [mul_pow (8*K)]; ring
    _ ≤ 1 := (div_le_one (by positivity)).2 hcount
  have hW : 8*K*W ≤ 1 := by
    by_contra! h
    have hh : (1 : ℝ)^5 < (8*K*W)^5 := by gcongr
    exact (not_lt_of_ge hpow) (by simpa only [one_pow] using hh)
  have hh := (le_div_iff₀ (by positivity : 0 < 8*K*D*2^N)).mp hε
  constructor <;> nlinarith only [hW, hh]

end
end MildCertificate.Gaussian
```
