```lean
open Set
open scoped InnerProductSpace

local notation "V₃" => EuclideanSpace ℝ (Fin 3)

/-- The antisymmetric spatial derivative of the force, evaluated on `(e,d)`. -/
noncomputable def profileCurlProbe (f : V₃ → ℝ → V₃) (e d x : V₃) (t : ℝ) : ℝ :=
  let A := iteratedFDerivWithin ℝ 1 (↿f) (univ ×ˢ Ici 0) (x, t)
  inner ℝ (A (fun _ => (e, (0 : ℝ)))) d - inner ℝ (A (fun _ => (d, (0 : ℝ)))) e

private theorem profileCurlProbe_bound {f : V₃ → ℝ → V₃}
    (hf : AdmissibleForce f) (e d : V₃) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x t, 0 ≤ t → |profileCurlProbe f e d x t| ≤ B := by
  obtain ⟨C, hC⟩ := hf.decay 1 0
  let L (u : V₃) := ‖(u, (0 : ℝ))‖
  have hL (u : V₃) : 0 ≤ L u := norm_nonneg _
  let M := max C 0
  have hM : 0 ≤ M := le_max_right _ _
  refine ⟨M * L e * ‖d‖ + M * L d * ‖e‖,
    add_nonneg (mul_nonneg (mul_nonneg hM (hL e)) (norm_nonneg _))
      (mul_nonneg (mul_nonneg hM (hL d)) (norm_nonneg _)), ?_⟩
  intro x t ht
  let A := iteratedFDerivWithin ℝ 1 (↿f) (univ ×ˢ Ici 0) (x, t)
  have hc : ‖A‖ ≤ C := by simpa [A] using hC x t ht
  have hop (u : V₃) : ‖A (fun _ => (u, (0 : ℝ)))‖ ≤ M * L u := by
    have hh : ‖A (fun _ => (u, (0 : ℝ)))‖ ≤ ‖A‖ * ∏ _i : Fin 1, L u :=
      A.le_opNorm _
    calc
      _ ≤ ‖A‖ * L u := by simpa using hh
      _ ≤ _ := mul_le_mul_of_nonneg_right (hc.trans (le_max_left _ _)) (hL u)
  have hi (u w : V₃) :
      ‖inner ℝ (A (fun _ => (u, (0 : ℝ)))) w‖ ≤ M * L u * ‖w‖ :=
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hop u) (norm_nonneg _))
  change |inner ℝ (A (fun _ => (e, (0 : ℝ)))) d -
    inner ℝ (A (fun _ => (d, (0 : ℝ)))) e| ≤ _
  rw [← Real.norm_eq_abs]
  exact (norm_sub_le _ _).trans (add_le_add (hi e d) (hi d e))

/-- A finite-time shrinking fixed profile must pass a joint critical-value test.
In the normalized vorticity balance, `ω z` is a scalar vorticity component
and `J z` its stretching plus viscous production. At *every* critical point
of *every* tested component, production must equal the same strictly positive
multiple of vorticity. A zero critical value must have zero production too.
The common multiplier also determines the squared-radius speed up to order `r⁴`. -/
theorem shrinking_vorticity_critical_values
    {ι : Type*} (e d : ι → V₃) (ω J : ι → V₃ → ℝ)
    {f : V₃ → ℝ → V₃} (hf : AdmissibleForce f)
    {r u : ℝ → ℝ} {a : ℝ → V₃} {drift : ℝ → V₃ → V₃}
    {T : ℝ} (hT : 0 < T) (hr : Continuous r) (hr0 : 0 < r 0) (hrT : r T = 0)
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt r (u t) t)
    {z₀ : ι} {q : V₃} (hq : HasFDerivAt (ω z₀) 0 q) (hq0 : ω z₀ q ≠ 0)
    (hbal : ∀ t ∈ Ioo 0 T, ∀ z y,
      -(2 * r t * u t) * ω z y + fderiv ℝ (ω z) y (drift t y) =
        J z y + (r t)^4 * profileCurlProbe f (e z) (d z) (a t + r t • y) t) :
    ∃ λ₀ : ℝ, 0 < λ₀ ∧
      (∀ z y, HasFDerivAt (ω z) 0 y → J z y = λ₀ * ω z y) ∧
      ∃ K : ℝ, 0 ≤ K ∧
        (∀ t ∈ Ioo 0 T, |2 * r t * u t + λ₀| ≤ K * (r t)^4) ∧
        ∀ t ∈ Ico 0 T, ∃ s ∈ Ioo t T,
          |(r t)^2 / (T - t) - λ₀| ≤ K * (r s)^4 := by
  classical
  choose B hB hforce using fun z => profileCurlProbe_bound hf (e z) (d z)
  have hraw (t : ℝ) (ht : t ∈ Ioo 0 T) (z : ι) (y : V₃)
      (hy : HasFDerivAt (ω z) 0 y) :
      |(2 * r t * u t) * ω z y + J z y| ≤ B z * (r t)^4 := by
    have hb := hbal t ht z y
    rw [hy.fderiv] at hb
    simp only [ContinuousLinearMap.zero_apply, add_zero] at hb
    have he : (2 * r t * u t) * ω z y + J z y =
        -((r t)^4 * profileCurlProbe f (e z) (d z) (a t + r t • y) t) := by
      linarith only [hb]
    rw [he, abs_neg, abs_mul, abs_of_nonneg (show 0 ≤ (r t)^4 by positivity)]
    calc
      _ ≤ (r t)^4 * B z :=
        mul_le_mul_of_nonneg_left (hforce z _ _ ht.1.le) (by positivity)
      _ = _ := mul_comm _ _
  let λ₀ := J z₀ q / ω z₀ q
  let K := B z₀ / |ω z₀ q|
  have ha : 0 < |ω z₀ q| := abs_pos.mpr hq0
  have hK : 0 ≤ K := div_nonneg (hB _) ha.le
  have hλq : λ₀ * ω z₀ q = J z₀ q := div_mul_cancel₀ _ hq0
  have hspeed (t : ℝ) (ht : t ∈ Ioo 0 T) :
      |2 * r t * u t + λ₀| ≤ K * (r t)^4 := calc
    _ = |(2 * r t * u t) * ω z₀ q + J z₀ q| / |ω z₀ q| := by
      apply (eq_div_iff ha.ne').2
      rw [← abs_mul, add_mul, hλq]
    _ ≤ (B z₀ * (r t)^4) / |ω z₀ q| :=
      div_le_div_of_nonneg_right (hraw t ht z₀ q hq) ha.le
    _ = _ := by dsimp only [K]; ring
  have hr2 : Continuous (fun t => (r t)^2) := hr.pow 2
  have hsq (t : ℝ) (ht : t ∈ Ioo 0 T) :
      HasDerivAt (fun s => (r s)^2) (2 * r t * u t) t := by
    convert (hd t ht).pow 2 using 1 <;> norm_num <;> ring
  have hpos : 0 < λ₀ := by
    by_contra! hneg
    obtain ⟨R, hR⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)
      ).exists_bound_of_continuousOn hr2.continuousOn
    let D := K * R
    let G (t : ℝ) := Real.exp (D * t) * (r t)^2
    have hcG : Continuous G := by dsimp only [G]; fun_prop
    have hG (t : ℝ) (ht : t ∈ Ioo 0 T) :
        HasDerivAt G (Real.exp (D * t) * (D * (r t)^2 + 2 * r t * u t)) t := by
      have hl : HasDerivAt (fun x : ℝ => D * x) D t := by
        simpa using (hasDerivAt_id t).const_mul D
      have he := (Real.hasDerivAt_exp (D * t)).comp t hl
      convert he.mul (hsq t ht) using 1 <;>
        (try dsimp only [G, Function.comp_apply, Pi.mul_apply]) <;> ring
    have hm : MonotoneOn G (Icc 0 T) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hcG.continuousOn
      · intro t ht
        rw [interior_Icc] at ht
        exact (hG t ht).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(hG t ht).deriv]
        apply mul_nonneg (Real.exp_pos _).le
        have hR' : (r t)^2 ≤ R := by
          simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] using
            hR t ⟨ht.1.le, ht.2.le⟩
        have hh := mul_le_mul_of_nonneg_left hR' (mul_nonneg hK (sq_nonneg (r t)))
        have hl := (abs_le.mp (hspeed t ht)).1
        dsimp only [D]
        nlinarith only [hh, hl, hneg]
    have hbad : (r 0)^2 ≤ 0 := by
      simpa [G, hrT] using
        hm (show (0 : ℝ) ∈ Icc 0 T from ⟨le_rfl, hT.le⟩)
          (show T ∈ Icc 0 T from ⟨hT.le, le_rfl⟩) hT.le
    exact (not_lt_of_ge hbad) (pow_pos hr0 2)
  refine ⟨λ₀, hpos, ?_, K, hK, hspeed, ?_⟩
  · intro z y hy
    let N := B z + K * |ω z y|
    have hc : IsClosed {t : ℝ | |J z y - λ₀ * ω z y| ≤ N * (r t)^4} :=
      isClosed_le continuous_const (continuous_const.mul (hr.pow 4))
    have hi : Ioo 0 T ⊆ {t : ℝ | |J z y - λ₀ * ω z y| ≤ N * (r t)^4} := by
      intro t ht
      change |J z y - λ₀ * ω z y| ≤ N * (r t)^4
      let v := 2 * r t * u t
      calc
        _ = |(v * ω z y + J z y) - (v + λ₀) * ω z y| := by congr 1 <;> ring
        _ ≤ |v * ω z y + J z y| + |(v + λ₀) * ω z y| := by
          simpa only [Real.norm_eq_abs] using
            norm_sub_le (v * ω z y + J z y) ((v + λ₀) * ω z y)
        _ ≤ B z * (r t)^4 + (K * (r t)^4) * |ω z y| := by
          rw [abs_mul (v + λ₀)]
          exact add_le_add (hraw t ht z y hy)
            (mul_le_mul_of_nonneg_right (hspeed t ht) (abs_nonneg _))
        _ = _ := by dsimp only [N]; ring
    have hTc : T ∈ closure (Ioo (0 : ℝ) T) := by
      rw [closure_Ioo hT.ne]
      exact ⟨hT.le, le_rfl⟩
    have h := closure_minimal hi hc hTc
    change |J z y - λ₀ * ω z y| ≤ N * (r T)^4 at h
    have hz : |J z y - λ₀ * ω z y| = 0 :=
      le_antisymm (by simpa [hrT] using h) (abs_nonneg _)
    exact sub_eq_zero.mp (abs_eq_zero.mp hz)
  · intro t ht
    have hdiff : DifferentiableOn ℝ (fun s => (r s)^2) (Ioo t T) :=
      fun s hs => (hsq s ⟨ht.1.trans_lt hs.1, hs.2⟩).differentiableAt.differentiableWithinAt
    obtain ⟨s, hs, he⟩ :=
      exists_deriv_eq_slope (fun x => (r x)^2) ht.2 hr2.continuousOn hdiff
    have hs' : s ∈ Ioo 0 T := ⟨ht.1.trans_lt hs.1, hs.2⟩
    rw [(hsq s hs').deriv] at he
    have he' : 2 * r s * u s = -((r t)^2 / (T - t)) := by
      simpa [hrT, neg_div] using he
    refine ⟨s, hs, ?_⟩
    calc
      _ = |-(2 * r s * u s + λ₀)| := by rw [he']; congr 1 <;> ring
      _ = _ := abs_neg _
      _ ≤ _ := hspeed s hs'
```
