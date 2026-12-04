```lean
namespace SwirlDatum

abbrev X := EuclideanSpace ℝ (Fin 3)

theorem compact_admissible {u : X → X} (cu : ContDiff ℝ ∞ u)
    (hu : HasCompactSupport u) (du : ∀ x, divR u x = 0) : AdmissibleInit u := by
  refine ⟨cu, du, ?_⟩
  intro m K
  let d := iteratedFDeriv ℝ m u
  have cd : Continuous d := ContDiff.continuous_iteratedFDeriv
    (show (m : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top) cu
  have hd : HasCompactSupport d := hu.iteratedFDeriv m
  have hp (x : X) : 0 < 1 + ‖x‖ := by positivity
  have cp₀ : Continuous (fun x : X => 1 + ‖x‖) := continuous_const.add continuous_norm
  have cp : Continuous (fun x : X => (1 + ‖x‖) ^ K) :=
    cp₀.rpow_const (fun x => Or.inl (hp x).ne')
  have hs : HasCompactSupport (fun x : X => ‖d x‖ * (1 + ‖x‖) ^ K) :=
    hd.norm.mul_right
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous (cd.norm.mul cp)
  refine ⟨C, fun x => (le_div_iff₀ (Real.rpow_pos_of_pos (hp x) K)).2 ?_⟩
  have hn := mul_nonneg (norm_nonneg (d x)) (Real.rpow_pos_of_pos (hp x) K).le
  simpa only [Real.norm_eq_abs, abs_of_nonneg hn] using hC x

noncomputable def e (i : Fin 3) : X := EuclideanSpace.single i 1

noncomputable def vec (A B C : X → ℝ) (x : X) : X :=
  A x • e 0 + B x • e 1 + C x • e 2

theorem div_vec {A B C : X → ℝ} {a b c : X →L[ℝ] ℝ} {x : X}
    (da : HasFDerivAt A a x) (db : HasFDerivAt B b x) (dc : HasFDerivAt C c x) :
    divR (vec A B C) x = a (e 0) + b (e 1) + c (e 2) := by
  have h : HasFDerivAt (vec A B C)
      (a.smulRight (e 0) + b.smulRight (e 1) + c.smulRight (e 2)) x :=
    ((da.smul_const _).add (db.smul_const _)).add (dc.smul_const _)
  unfold divR
  rw [h.fderiv]
  change (LinearMap.trace ℝ X)
    ((a.toLinearMap.smulRight (e 0) + b.toLinearMap.smulRight (e 1)) +
      c.toLinearMap.smulRight (e 2)) = _
  rw [map_add, map_add, LinearMap.trace_smulRight, LinearMap.trace_smulRight,
    LinearMap.trace_smulRight]
  rfl

noncomputable def coord (i : Fin 3) : X →L[ℝ] ℝ := EuclideanSpace.proj i

@[simp] theorem coord_e (i j : Fin 3) : coord i (e j) = if i = j then 1 else 0 := by
  change EuclideanSpace.single j (1 : ℝ) i = _
  simp [EuclideanSpace.single]

noncomputable def s (x : X) := coord 0 x * coord 0 x + coord 1 x * coord 1 x

noncomputable def ds (x : X) : X →L[ℝ] ℝ :=
  (coord 0 x • coord 0 + coord 0 x • coord 0) +
  (coord 1 x • coord 1 + coord 1 x • coord 1)

theorem has_s (x : X) : HasFDerivAt s (ds x) x :=
  (((coord 0).hasFDerivAt).fun_mul (coord 0).hasFDerivAt).add
    (((coord 1).hasFDerivAt).fun_mul (coord 1).hasFDerivAt)

noncomputable def cyl (A B C : X → ℝ) : X → X :=
  vec (fun x => coord 0 x * A x - coord 1 x * B x)
      (fun x => coord 1 x * A x + coord 0 x * B x) C

theorem cyl_div {A B C : X → ℝ} {x : X} {As Az Bs Bz Cs Cz : ℝ}
    (hA : HasFDerivAt A (As • ds x + Az • coord 2) x)
    (hB : HasFDerivAt B (Bs • ds x + Bz • coord 2) x)
    (hC : HasFDerivAt C (Cs • ds x + Cz • coord 2) x) :
    divR (cyl A B C) x = 2 * A x + 2 * s x * As + Cz := by
  have h := div_vec (A := fun y => coord 0 y * A y - coord 1 y * B y)
    (B := fun y => coord 1 y * A y + coord 0 y * B y)
    (((coord 0).hasFDerivAt.fun_mul hA).sub ((coord 1).hasFDerivAt.fun_mul hB))
    (((coord 1).hasFDerivAt.fun_mul hA).add ((coord 0).hasFDerivAt.fun_mul hB)) hC
  unfold cyl
  rw [h]
  simp [ds, s, smul_eq_mul]
  ring

noncomputable def sep (L V : ℝ → ℝ) (x : X) := L (s x) * V (coord 2 x)

theorem sep_smooth {L V : ℝ → ℝ} (hL : ContDiff ℝ ∞ L) (hV : ContDiff ℝ ∞ V) :
    ContDiff ℝ ∞ (sep L V) := by
  have cs : ContDiff ℝ ∞ s := ((coord 0).contDiff.mul (coord 0).contDiff).add
    ((coord 1).contDiff.mul (coord 1).contDiff)
  exact (hL.comp cs).mul (hV.comp (coord 2).contDiff)

theorem sep_deriv {L V : ℝ → ℝ} {x : X} {l v : ℝ}
    (hL : HasDerivAt L l (s x)) (hV : HasDerivAt V v (coord 2 x)) :
    HasFDerivAt (sep L V)
      ((V (coord 2 x) * l) • ds x + (L (s x) * v) • coord 2) x := by
  unfold sep
  rw [add_comm ((V (coord 2 x) * l) • ds x) _, ← smul_smul, ← smul_smul]
  exact (hL.comp_hasFDerivAt x (has_s x)).fun_mul
    (hV.comp_hasFDerivAt x (coord 2).hasFDerivAt)

theorem sep_compact {L V : ℝ → ℝ} (hL : HasCompactSupport L) (hV : HasCompactSupport V) :
    HasCompactSupport (sep L V) := by
  obtain ⟨R, hR, h1⟩ := hL.exists_pos_le_norm
  obtain ⟨Z, hZ, h2⟩ := hV.exists_pos_le_norm
  apply HasCompactSupport.intro (isCompact_closedBall (0 : X) (R + Z + 1))
  intro x hx
  have hn : R + Z + 1 < ‖x‖ := by simpa [Metric.mem_closedBall, not_le] using hx
  unfold sep
  by_cases hs : R ≤ ‖s x‖
  · rw [h1 _ hs, zero_mul]
  · suffices hz : Z ≤ ‖coord 2 x‖ by rw [h2 _ hz, mul_zero]
    by_contra hz
    have hs' : s x < R := (le_abs_self _).trans_lt (lt_of_not_ge hs)
    have hn' : ‖x‖ ^ 2 = s x + (coord 2 x) ^ 2 := by
      change ‖x‖ ^ 2 = (x 0 * x 0 + x 1 * x 1) + x 2 ^ 2
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
      ring
    have hz' := pow_le_pow_left₀ (norm_nonneg (coord 2 x)) (lt_of_not_ge hz).le 2
    rw [Real.norm_eq_abs, sq_abs] at hz'
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ R + Z + 1) hn.le 2
    nlinarith only [hn', hs', hz', hsq, sq_nonneg R, mul_nonneg hR.le hZ.le, hR, hZ]

noncomputable def axialFactor (K : ℝ → ℝ) (y : ℝ) := 2 * (K y + y * deriv K y)

noncomputable def packet (K V β η : ℝ → ℝ) : X → X :=
  cyl (sep (-K) (deriv V)) (sep β η) (sep (axialFactor K) V)

theorem packet_admissible {K V β η : ℝ → ℝ}
    (cK : ContDiff ℝ ∞ K) (cV : ContDiff ℝ ∞ V)
    (cβ : ContDiff ℝ ∞ β) (cη : ContDiff ℝ ∞ η)
    (hK : HasCompactSupport K) (hV : HasCompactSupport V)
    (hβ : HasCompactSupport β) (hη : HasCompactSupport η) :
    AdmissibleInit (packet K V β η) := by
  have cK' := (contDiff_infty_iff_deriv.mp cK).2
  have cV' := (contDiff_infty_iff_deriv.mp cV).2
  have cD : ContDiff ℝ ∞ (axialFactor K) := contDiff_const.mul
    (cK.add (contDiff_id.mul cK'))
  have hD : HasCompactSupport (axialFactor K) := (hK.add (hK.deriv.mul_left
    (f := id))).mul_left
  have ca := sep_smooth cK.neg cV'
  have cb := sep_smooth cβ cη
  have cc := sep_smooth cD cV
  have ha := sep_compact hK.neg hV.deriv
  have hb := sep_compact hβ hη
  have hc := sep_compact hD hV
  apply compact_admissible
  · unfold packet cyl vec
    fun_prop
  · have cm (i : Fin 3) {L : X → ℝ} (hl : HasCompactSupport L) :
        HasCompactSupport (fun x => coord i x * L x) := hl.mul_left
    have xh := ((cm 0 ha).sub (cm 1 hb)).smul_right (f' := fun _ => e 0)
    have yh := ((cm 1 ha).add (cm 0 hb)).smul_right (f' := fun _ => e 1)
    exact (xh.add yh).add (hc.smul_right (f' := fun _ => e 2))
  · intro x
    have hd {L : ℝ → ℝ} (cL : ContDiff ℝ ∞ L) (y : ℝ) :
        HasDerivAt L (deriv L y) y := ((contDiff_infty_iff_deriv.mp cL).1 y).hasDerivAt
    have h := cyl_div (sep_deriv (hd cK (s x)).neg (hd cV' _))
      (sep_deriv (hd cβ _) (hd cη _)) (sep_deriv (hd cD _) (hd cV _))
    calc
      divR (packet K V β η) x = _ := h
      _ = 0 := by simp only [sep, Pi.neg_apply, axialFactor]; ring

end SwirlDatum
```
