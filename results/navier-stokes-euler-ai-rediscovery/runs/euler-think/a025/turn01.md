```lean
namespace HalvingAction

/-- A bounded material marker cannot acquire mass from spatial infinity through
cutoffs with vanishing gradient: if `M a = 0`, taking `δ = b - a` bounds `M b`
by `2 * (b - a)^2 * L^2 * E`. This uses the energy ceiling, not an energy
inequality relative to the initial datum. -/
theorem marked_cutoff_mass_comparison
    {u₀ : X → X} {v : X → ℝ → X} {p : X → ℝ → ℝ}
    (hs : EulerGlobalSol u₀ v p) :
    ∃ E : ℝ, 0 < E ∧
      ∀ (a b δ : ℝ), 0 ≤ a → a < b → 0 < δ →
      ∀ (χ : X → ℝ) (ρ : X → ℝ → ℝ) (L : ℝ),
        (∀ x, ‖fderiv ℝ χ x‖ ≤ L) →
        (∀ t ∈ Ioo a b, ∀ x, ρ x t ∈ Icc 0 1) →
        let m := fun (t : ℝ) (x : X) => ρ x t * χ x ^ 2
        let f := fun (t : ℝ) (x : X) =>
          2 * ρ x t * χ x * fderiv ℝ χ x (v x t)
        let M := fun t => ∫ x : X, m t x
        ContinuousOn M (Icc a b) →
        (∀ t ∈ Ioo a b, Integrable (m t)) →
        (∀ t ∈ Ioo a b, Integrable (f t)) →
        (∀ t ∈ Ioo a b, HasDerivAt M (∫ x : X, f t x) t) →
        M b / (b - a + δ) - M a / δ ≤ L ^ 2 * E * (b - a) := by
  obtain ⟨E, hE⟩ := hs.bounded_energy
  have h₀ : 0 ≤ ∫ x : X, ‖v x 0‖ ^ 2 := integral_nonneg (fun _ => sq_nonneg _)
  refine ⟨E, h₀.trans_lt (hE 0 le_rfl), ?_⟩
  intro a b δ ha hab hδ χ ρ L hχ hρ
  dsimp only
  intro cM im iF dM
  let m := fun (t : ℝ) (x : X) => ρ x t * χ x ^ 2
  let f := fun (t : ℝ) (x : X) => 2 * ρ x t * χ x * fderiv ℝ χ x (v x t)
  let M := fun t => ∫ x : X, m t x
  let J := fun t => M t / (t - a + δ)
  let D := fun t => ((∫ x : X, f t x) * (t - a + δ) - M t) / (t - a + δ) ^ 2
  have pos (t : ℝ) (ht : t ∈ Icc a b) : 0 < t - a + δ :=
    add_pos_of_nonneg_of_pos (sub_nonneg.mpr ht.1) hδ
  have cJ : ContinuousOn J (Icc a b) :=
    cM.div ((continuousOn_id.sub continuousOn_const).add continuousOn_const)
      (fun t ht => (pos t ht).ne')
  have dJ (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt J (D t) t := by
    have dd : HasDerivAt (fun s : ℝ => s - a + δ) 1 t :=
      ((hasDerivAt_id t).sub_const a).add_const δ
    convert (dM t ht).div dd (pos t ⟨ht.1.le, ht.2.le⟩).ne' using 1 <;>
      first | rfl | (simp only [D, M, m, f, mul_one, one_mul] <;> ring)
  have bound (t : ℝ) (ht : t ∈ Ioo a b) : D t ≤ L ^ 2 * E := by
    let s := t - a + δ
    have hpos : 0 < s := pos t ⟨ht.1.le, ht.2.le⟩
    have hLp : MemLp (fun x => ‖v x t‖) 2 := hs.square_integrable t (ha.trans ht.1.le)
    have iv : Integrable (fun x : X => ‖v x t‖ ^ 2) :=
      (memLp_two_iff_integrable_sq hLp.aestronglyMeasurable).1 hLp
    have point (x : X) :
        s * f t x - m t x ≤ (s ^ 2 * L ^ 2) * ‖v x t‖ ^ 2 := by
      let z := fderiv ℝ χ x (v x t)
      have hz : ‖z‖ ≤ L * ‖v x t‖ :=
        ((fderiv ℝ χ x).le_opNorm (v x t)).trans
          (mul_le_mul_of_nonneg_right (hχ x) (norm_nonneg _))
      have hz₂ : z ^ 2 ≤ L ^ 2 * ‖v x t‖ ^ 2 := by
        simpa only [Real.norm_eq_abs, sq_abs, mul_pow] using
          pow_le_pow_left₀ (norm_nonneg z) hz 2
      obtain ⟨hw, hw'⟩ := hρ t ht x
      change s * (2 * ρ x t * χ x * z) - ρ x t * χ x ^ 2 ≤ _
      nlinarith only [mul_nonneg hw (sq_nonneg (s * z - χ x)),
        mul_nonneg (sub_nonneg.mpr hw') (sq_nonneg (s * z)),
        mul_le_mul_of_nonneg_left hz₂ (sq_nonneg s)]
    change ((∫ x : X, f t x) * s - M t) / s ^ 2 ≤ L ^ 2 * E
    apply (div_le_iff₀ (sq_pos_of_pos hpos)).2
    calc
      (∫ x : X, f t x) * s - M t = ∫ x : X, s * f t x - m t x := by
        rw [integral_sub ((iF t ht).const_mul s) (im t ht), integral_const_mul]
        dsimp only [M]
        ring
      _ ≤ ∫ x : X, (s ^ 2 * L ^ 2) * ‖v x t‖ ^ 2 :=
        integral_mono (((iF t ht).const_mul s).sub (im t ht)) (iv.const_mul _) point
      _ = (s ^ 2 * L ^ 2) * (∫ x : X, ‖v x t‖ ^ 2) := by rw [integral_const_mul]
      _ ≤ (s ^ 2 * L ^ 2) * E :=
        mul_le_mul_of_nonneg_left (hE t (ha.trans ht.1.le)).le
          (mul_nonneg (sq_nonneg s) (sq_nonneg L))
      _ = L ^ 2 * E * s ^ 2 := by ring
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope J D hab cJ dJ
  have hb := bound t ht
  rw [he] at hb
  simpa only [J, M, m, sub_self, zero_add] using
    (div_le_iff₀ (sub_pos.mpr hab)).1 hb

end HalvingAction
```
