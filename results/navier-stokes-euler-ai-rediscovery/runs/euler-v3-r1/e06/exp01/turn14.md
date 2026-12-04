```lean
namespace VortexTube.Shear

-- On the straight core the label interval [0,S] is fixed for the whole leg.
-- Its length is S sqrt(1+1/e), even though S may change on the next leg.
theorem straight_flux_rate {ε : ℝ → ℝ} {t : ℝ} (Φ S : ℝ)
    (he : 0 < ε t) (ht : HasDerivAt ε (-1) t) :
    HasDerivAt (fun s => Φ * S * Real.sqrt (1 + 1 / ε s))
      (Φ * S / (2 * ε t ^ 2 * Real.sqrt (1 + 1 / ε t))) t := by
  have hi : HasDerivAt (fun s => 1 / ε s) (1 / ε t ^ 2) t := by
    convert (hasDerivAt_const t (1 : ℝ)).div ht he.ne' using 1 <;>
      first | rfl | ring
  have hr : HasDerivAt (fun s => 1 + 1 / ε s) (1 / ε t ^ 2) t := by
    convert (hasDerivAt_const t (1 : ℝ)).add hi using 1 <;> first | rfl | ring
  have hp : 0 < 1 + 1 / ε t := by positivity
  convert (hr.sqrt hp.ne').const_mul (Φ * S) using 1 <;>
    first | rfl | (field_simp [he.ne', (Real.sqrt_pos.mpr hp).ne']; ring)

-- This is exactly the projected cap velocity difference times flux;
-- the unit tangent is constant in q, so there is no curvature contribution.
theorem cap_rate (Φ S e : ℝ) (he : 0 < e) :
    Φ * (S / (2 * e * Real.sqrt e)) *
        ((1 / Real.sqrt e) / Real.sqrt (1 + 1 / e)) =
      Φ * S / (2 * e ^ 2 * Real.sqrt (1 + 1 / e)) := by
  have hr := Real.sq_sqrt he.le
  have hpos : 0 < Real.sqrt (1 + 1 / e) := by positivity
  field_simp [(Real.sqrt_pos.mpr he).ne', he.ne', hpos.ne'] <;>
    nlinarith only [hr, congrArg (fun x : ℝ => Φ * S * e * x) hr]

theorem linear_velocity_energy (S A : ℝ) :
    (∫ q in 0..S, (A * q) ^ 2) = A ^ 2 * S ^ 3 / 3 := by
  have hd (q : ℝ) (_ : q ∈ uIcc 0 S) :
      HasDerivAt (fun x : ℝ => (A ^ 2 / 3) * x ^ 3) ((A * q) ^ 2) q := by
    convert ((hasDerivAt_id q).pow 3).const_mul (A ^ 2 / 3) using 1 <;>
      first | rfl | (simp only [id_eq]; ring)
  have hc : Continuous (fun q : ℝ => (A * q) ^ 2) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 S)]
  ring

theorem straight_core_energy (S e : ℝ) (he : 0 < e) :
    (∫ q in 0..S, ((1 / (2 * e * Real.sqrt e)) * q) ^ 2) =
      (S / e) ^ 3 / 12 := by
  rw [linear_velocity_energy]
  simp only [div_pow, mul_pow, Real.sq_sqrt he.le, one_pow]
  field_simp [he.ne'] <;> ring

-- The cap rate can diverge even with fixed positive flux, vanishing
-- div-direction and curvature costs, and bounded kinetic energy on the tube.
theorem terminal_core_budget {M : ℝ} (hM : 1 < M) :
    let e := 1 / (4 * M ^ 2 - 1)
    (∫ q in 0..e, ((1 / (2 * e * Real.sqrt e)) * q) ^ 2) = 1 / 12 ∧
      e / (2 * e ^ 2 * (2 * M)) = M - 1 / (4 * M) := by
  let e := 1 / (4 * M ^ 2 - 1)
  have hm : 0 < M := by linarith
  have hd : 0 < 4 * M ^ 2 - 1 := by nlinarith
  have he : 0 < e := one_div_pos.mpr hd
  change (∫ q in 0..e, ((1 / (2 * e * Real.sqrt e)) * q) ^ 2) = 1 / 12 ∧ _
  constructor
  · rw [straight_core_energy _ _ he, div_self he.ne', one_pow]
  · change e / (2 * e ^ 2 * (2 * M)) = M - 1 / (4 * M)
    have hinv : e * (4 * M ^ 2 - 1) = 1 := by
      dsimp [e]
      field_simp [hd.ne']
    field_simp [he.ne', hm.ne'] <;>
      nlinarith only [hinv, congrArg (fun x : ℝ => e * x) hinv]

end VortexTube.Shear
```
