```lean
open MeasureTheory

local notation "CutSpace" => EuclideanSpace ℝ (Fin 3)

private theorem cutoff_pair_estimate {a b : CutSpace → ℝ} {M : ℝ}
    (ha : AEStronglyMeasurable a volume) (hb : AEStronglyMeasurable b volume)
    (hia : Integrable (fun x => a x ^ 2)) (hib : Integrable (fun x => b x ^ 2))
    (hM : 0 < M) (hMass : (∫ x, a x ^ 2) ≤ M) :
    Integrable (fun x => a x * b x) ∧
      (∫ x, a x * b x) ^ 2 ≤ M * ∫ x, b x ^ 2 := by
  have hi : Integrable (fun x => a x * b x) := by
    refine (hia.add hib).mono' (ha.mul hb) (Filter.Eventually.of_forall ?_)
    intro x
    change ‖a x * b x‖ ≤ a x ^ 2 + b x ^ 2
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith only [sq_nonneg (a x + b x), sq_nonneg (a x - b x),
      sq_nonneg (a x), sq_nonneg (b x)]
  let j := ∫ x, a x * b x
  have weighted : (2 * j * M) * j ≤ j ^ 2 * M + M ^ 2 * ∫ x, b x ^ 2 := calc
    _ = ∫ x, (2 * j * M) * (a x * b x) := by rw [integral_const_mul]
    _ ≤ ∫ x, j ^ 2 * a x ^ 2 + M ^ 2 * b x ^ 2 :=
      integral_mono (hi.const_mul _) ((hia.const_mul _).add (hib.const_mul _))
        (fun x => by nlinarith only [sq_nonneg (j * a x - M * b x)])
    _ = j ^ 2 * (∫ x, a x ^ 2) + M ^ 2 * ∫ x, b x ^ 2 := by
      rw [integral_add (hia.const_mul _) (hib.const_mul _)]
      simp only [integral_const_mul]
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left hMass (sq_nonneg j)) _
  refine ⟨hi, ?_⟩
  change j ^ 2 ≤ M * ∫ x, b x ^ 2
  by_contra! h
  nlinarith only [weighted, mul_pos hM (sub_pos.mpr h)]

set_option maxHeartbeats 2400000 in
theorem cutoff_local_pressure_kinetic_and_tail_flux
    {v : CutSpace → CutSpace} {χ g p : CutSpace → ℝ}
    (hv : Continuous v) (hχ : Continuous χ) (hg : Continuous g)
    (hχ₀ : ∀ x, 0 ≤ χ x) (hχ₁ : ∀ x, χ x ≤ 1)
    (hg₀ : ∀ x, 0 ≤ g x) (hg₁ : ∀ x, g x ≤ 1)
    (hgi : Integrable (fun x => g x ^ 2))
    (hp : AEStronglyMeasurable p volume) (hpi : Integrable (fun x => p x ^ 2))
    (hpressure : (∫ x, p x ^ 2) ≤ ∫ x, (χ x ^ 7 * ‖v x‖ ^ 2) ^ 2)
    {E D R L : ℝ} (hE : 0 < E) (hD : 0 ≤ D) (hR : 0 < R) (hL : 0 ≤ L)
    (hu : Integrable (fun x => ‖v x‖ ^ 2)) (he : (∫ x, ‖v x‖ ^ 2) ≤ E)
    (hw : Integrable (fun x => (χ x ^ 4 * ‖v x‖) ^ 6))
    (hd : (∫ x, (χ x ^ 4 * ‖v x‖) ^ 6) ≤ D ^ 3) :
    let F := fun x => g x * ‖v x‖ / R * (|p x| + χ x ^ 7 * ‖v x‖ ^ 2 + L)
    Integrable F ∧ ∀ ε : ℝ, 0 < ε →
      (∫ x, F x) ≤ ε * D + 16 * E ^ 3 / (R ^ 4 * ε ^ 3) +
        L / R * Real.sqrt (E * ∫ x, g x ^ 2) := by
  let U := fun x : CutSpace => ‖v x‖
  let C := fun x : CutSpace => (χ x ^ 4 * U x) ^ 3
  let S := fun x : CutSpace => χ x ^ 7 * U x ^ 2
  let V := fun x : CutSpace => g x * U x
  let Z := fun x : CutSpace => |p x| + S x
  let F := fun x : CutSpace => V x / R * (Z x + L)
  change Integrable F ∧ ∀ ε : ℝ, 0 < ε →
    (∫ x, F x) ≤ ε * D + 16 * E ^ 3 / (R ^ 4 * ε ^ 3) +
      L / R * Real.sqrt (E * ∫ x, g x ^ 2)
  have hUm : Continuous U := hv.norm
  have hCm : Continuous C := ((hχ.pow 4).mul hUm).pow 3
  have hSm : Continuous S := (hχ.pow 7).mul (hUm.pow 2)
  have hVm : Continuous V := hg.mul hUm
  have hZm : AEStronglyMeasurable Z volume := by
    simpa only [Z, Real.norm_eq_abs] using hp.norm.add hSm.aestronglyMeasurable
  have hU₀ (x : CutSpace) : 0 ≤ U x := norm_nonneg _
  have hC₀ (x : CutSpace) : 0 ≤ C x := by dsimp [C, U]; positivity
  have hCpow (x : CutSpace) : C x ^ 2 = (χ x ^ 4 * U x) ^ 6 := by
    dsimp only [C]; ring
  have hCi : Integrable (fun x => C x ^ 2) := by simpa only [hCpow] using hw
  have hCd : (∫ x, C x ^ 2) ≤ D ^ 3 := by simpa only [hCpow] using hd
  obtain ⟨hYC, hYsq⟩ := cutoff_pair_estimate
    hUm.aestronglyMeasurable hCm.aestronglyMeasurable hu hCi hE he
  let Y := ∫ x, U x * C x
  have hY₂ : Y ^ 2 ≤ E * D ^ 3 :=
    hYsq.trans (mul_le_mul_of_nonneg_left hCd hE.le)
  have hSpt (x : CutSpace) : S x ^ 2 ≤ U x * C x := calc
    _ = (U x * C x) * χ x ^ 2 := by dsimp only [C, S]; ring
    _ ≤ (U x * C x) * 1 := mul_le_mul_of_nonneg_left
      (by simpa using pow_le_pow_left₀ (hχ₀ x) (hχ₁ x) 2) (mul_nonneg (hU₀ x) (hC₀ x))
    _ = _ := mul_one _
  have hSi : Integrable (fun x => S x ^ 2) := by
    refine hYC.mono' (hSm.pow 2).aestronglyMeasurable (Filter.Eventually.of_forall ?_)
    intro x
    simpa only [Real.norm_of_nonneg (sq_nonneg (S x))] using hSpt x
  have hSY : (∫ x, S x ^ 2) ≤ Y := integral_mono hSi hYC hSpt
  have hpS : (∫ x, p x ^ 2) ≤ ∫ x, S x ^ 2 := hpressure
  have hZpt (x : CutSpace) : Z x ^ 2 ≤ 2 * (p x ^ 2 + S x ^ 2) := by
    dsimp only [Z]
    nlinarith only [sq_nonneg (|p x| - S x), sq_abs (p x)]
  have hmajor : Integrable (fun x => 2 * (p x ^ 2 + S x ^ 2)) := (hpi.add hSi).const_mul 2
  have hZi : Integrable (fun x => Z x ^ 2) := by
    have hm : AEStronglyMeasurable (fun x => Z x ^ 2) volume := by
      simpa only [pow_two] using hZm.mul hZm
    refine hmajor.mono' hm (Filter.Eventually.of_forall ?_)
    intro x
    simpa only [Real.norm_of_nonneg (sq_nonneg (Z x))] using hZpt x
  have hZY : (∫ x, Z x ^ 2) ≤ 4 * Y := calc
    _ ≤ ∫ x, 2 * (p x ^ 2 + S x ^ 2) := integral_mono hZi hmajor hZpt
    _ = 2 * ((∫ x, p x ^ 2) + ∫ x, S x ^ 2) := by rw [integral_const_mul, integral_add hpi hSi]
    _ ≤ _ := by linarith only [hpS, hSY]
  have hVpt (x : CutSpace) : V x ^ 2 ≤ U x ^ 2 := by
    apply pow_le_pow_left₀ (mul_nonneg (hg₀ x) (hU₀ x))
    simpa only [V, one_mul] using mul_le_mul_of_nonneg_right (hg₁ x) (hU₀ x)
  have hVi : Integrable (fun x => V x ^ 2) := by
    refine hu.mono' (hVm.pow 2).aestronglyMeasurable (Filter.Eventually.of_forall ?_)
    intro x
    simpa only [Real.norm_of_nonneg (sq_nonneg (V x))] using hVpt x
  have hVE : (∫ x, V x ^ 2) ≤ E := (integral_mono hVi hu hVpt).trans he
  obtain ⟨hiN, hn₂⟩ := cutoff_pair_estimate hVm.aestronglyMeasurable hZm hVi hZi hE hVE
  let N := ∫ x, V x * Z x
  have hn₄ : N ^ 4 ≤ 16 * E ^ 3 * D ^ 3 := calc
    _ = (N ^ 2) ^ 2 := by ring
    _ ≤ (E * (4 * Y)) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg N) (hn₂.trans (mul_le_mul_of_nonneg_left hZY hE.le)) 2
    _ = (16 * E ^ 2) * Y ^ 2 := by ring
    _ ≤ (16 * E ^ 2) * (E * D ^ 3) := mul_le_mul_of_nonneg_left hY₂ (by positivity)
    _ = _ := by ring
  obtain ⟨hiT, ht₂⟩ := cutoff_pair_estimate
    hUm.aestronglyMeasurable hg.aestronglyMeasurable hu hgi hE he
  let T := ∫ x, U x * g x
  have hT : T ≤ Real.sqrt (E * ∫ x, g x ^ 2) := by
    have hnn := mul_nonneg hE.le (integral_nonneg fun x : CutSpace => sq_nonneg (g x))
    by_contra! h
    have hlt : Real.sqrt (E * ∫ x, g x ^ 2) ^ 2 < T ^ 2 := by gcongr
    rw [Real.sq_sqrt hnn] at hlt
    exact (not_lt_of_ge ht₂) hlt
  have split : F = fun x => R⁻¹ * (V x * Z x) + (L / R) * (U x * g x) := by
    funext x
    dsimp only [F, V, div_eq_mul_inv]
    ring
  have hiN' := hiN.const_mul R⁻¹
  have hiT' := hiT.const_mul (L / R)
  have hmass : (∫ x, F x) = N / R + L / R * T := by
    rw [split, integral_add hiN' hiT']
    simp only [integral_const_mul, N, T, div_eq_mul_inv]
    ring
  refine ⟨split ▸ hiN'.add hiT', ?_⟩
  intro ε hε
  let r := 16 * E ^ 3 / (R ^ 4 * ε ^ 3)
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hs₀ : 0 ≤ ε * D + r := add_nonneg (mul_nonneg hε.le hD) hr
  have hpow : (N / R) ^ 4 ≤ (ε * D + r) ^ 4 := calc
    _ = N ^ 4 / R ^ 4 := div_pow _ _ _
    _ ≤ (16 * E ^ 3 * D ^ 3) / R ^ 4 := div_le_div_of_nonneg_right hn₄ (by positivity)
    _ = (ε * D) ^ 3 * r := by dsimp only [r]; field_simp [hR.ne', hε.ne'] <;> ring
    _ ≤ (ε * D + r) ^ 3 * (ε * D + r) :=
      mul_le_mul (pow_le_pow_left₀ (mul_nonneg hε.le hD) (le_add_of_nonneg_right hr) 3)
        (le_add_of_nonneg_left (mul_nonneg hε.le hD)) hr (by positivity)
    _ = _ := by ring
  have hN : N / R ≤ ε * D + r := by
    by_contra! h
    exact (not_lt_of_ge hpow) (by gcongr)
  rw [hmass]
  exact add_le_add hN (mul_le_mul_of_nonneg_left hT (div_nonneg hL hR.le))
```
