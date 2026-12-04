```lean
namespace MollifierDiagonal

open Filter Topology

noncomputable section

def residual (X Y Z : ℂ) : ℂ :=
  (1 - Z) * (1 - X - Y + Z) / ((1 - X) * (1 - Y))

theorem four_valuations {W : ℂ} (hW : ‖W‖ < 1) (X Y Z : ℂ) :
    HasSum (fun j : ℕ => W^j - X * W^j - Y * W^j + Z * W^j)
      ((1 - X - Y + Z) / (1 - W)) := by
  have h := hasSum_geometric_of_norm_lt_one hW
  simpa only [div_eq_mul_inv, add_mul, sub_mul, one_mul] using
    (((h.sub (h.mul_left X)).sub (h.mul_left Y)).add (h.mul_left Z))

theorem extract_local {W X Y Z : ℂ} (hW : 1 - W ≠ 0) (hX : 1 - X ≠ 0)
    (hY : 1 - Y ≠ 0) (hZ : 1 - Z ≠ 0) :
    (1 - X - Y + Z) / (1 - W) =
      ((1 - X) * (1 - Y) / ((1 - W) * (1 - Z))) * residual X Y Z := by
  unfold residual
  field_simp [hW, hX, hY, hZ]

theorem residual_sub_one {X Y Z : ℂ} (hX : 1 - X ≠ 0) (hY : 1 - Y ≠ 0) :
    residual X Y Z - 1 = -((Z - X) * (Z - Y)) / ((1 - X) * (1 - Y)) := by
  unfold residual
  field_simp [hX, hY] <;> ring

def twist (p : ℝ) (x y : ℂ) : ℂ :=
  Complex.exp ((Real.log p : ℂ) * (-1 - x - y))

theorem twist_eq_cpow {p : ℝ} (hp : 0 < p) (x y : ℂ) :
    twist p x y = (p : ℂ) ^ (-1 - x - y) := by
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [twist, Complex.cpow_def_of_ne_zero hp', Complex.ofReal_log hp.le]

def factor (p : ℝ) (u v α β : ℂ) : ℂ :=
  residual (twist p u β) (twist p v α) (twist p u v)

def gap : ℝ := 1 - (2 : ℝ) ^ (-(7/8 : ℝ))

theorem gap_pos : 0 < gap := by
  unfold gap
  apply sub_pos.mpr
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h : Real.log 2 * (-(7/8 : ℝ)) < 0 :=
    mul_neg_of_pos_of_neg (Real.log_pos (by norm_num)) (by norm_num)
  simpa only [Real.exp_zero] using Real.exp_lt_exp.mpr h

theorem twist_norm {p : ℝ} (hp : 1 ≤ p) {x y : ℂ}
    (hx : ‖x‖ ≤ 1/16) (hy : ‖y‖ ≤ 1/16) :
    ‖twist p x y‖ ≤ p ^ (-(7/8 : ℝ)) := by
  have hp₀ : 0 < p := by linarith
  rw [twist, Complex.norm_exp, Real.rpow_def_of_pos hp₀]
  apply Real.exp_le_exp.mpr
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.sub_re, Complex.neg_re, Complex.one_re]
  apply mul_le_mul_of_nonneg_left _ (Real.log_nonneg hp)
  linarith [(abs_le.mp ((Complex.abs_re_le_norm x).trans hx)).1,
    (abs_le.mp ((Complex.abs_re_le_norm y).trans hy)).1]

theorem twist_deriv (p : ℝ) (x y : ℂ) :
    HasDerivAt (fun z => twist p x z) (-(Real.log p : ℂ) * twist p x y) y := by
  have h := (Complex.hasDerivAt_exp _).comp y
    (((hasDerivAt_const y (-1 - x)).sub (hasDerivAt_id y)).const_mul (Real.log p : ℂ))
  simpa [twist, Function.comp_def, mul_comm] using h

theorem twist_lipschitz {p : ℝ} (hp : 1 ≤ p) {x y z : ℂ}
    (hx : ‖x‖ ≤ 1/16) (hy : ‖y‖ ≤ 1/16) (hz : ‖z‖ ≤ 1/16) :
    ‖twist p x z - twist p x y‖ ≤
      (Real.log p * p ^ (-(7/8 : ℝ))) * ‖z - y‖ := by
  let D := Metric.closedBall (0 : ℂ) (1/16)
  have memD (w : ℂ) : w ∈ D ↔ ‖w‖ ≤ 1/16 := by
    simp [D, Metric.mem_closedBall]
  have hb (w : ℂ) (hw : w ∈ D) :
      ‖-(Real.log p : ℂ) * twist p x w‖ ≤ Real.log p * p ^ (-(7/8 : ℝ)) := by
    simpa [norm_mul, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hp)] using
      mul_le_mul_of_nonneg_left (twist_norm hp hx ((memD w).mp hw)) (Real.log_nonneg hp)
  exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun w _ => (twist_deriv p x w).hasDerivWithinAt) hb
    (convex_closedBall _ _) ((memD y).mpr hy) ((memD z).mpr hz)

theorem shift_swap (p : ℝ) (x y : ℂ) : twist p x y = twist p y x := by
  unfold twist
  rw [show -1 - x - y = -1 - y - x by ring]

def majorant (p : ℝ) : ℝ :=
  (Real.log p)^2 * p ^ (-(7/4 : ℝ)) / gap^2

theorem factor_error {p : ℝ} (hp : 2 ≤ p) {u v α β : ℂ}
    (hu : ‖u‖ ≤ 1/16) (hv : ‖v‖ ≤ 1/16)
    (hα : ‖α‖ ≤ 1/16) (hβ : ‖β‖ ≤ 1/16) :
    ‖factor p u v α β - 1‖ ≤ ‖u - α‖ * ‖v - β‖ * majorant p := by
  have hp₁ : 1 ≤ p := by linarith
  have hp₀ : 0 < p := by linarith
  let X := twist p u β
  let Y := twist p v α
  let Z := twist p u v
  let L := Real.log p * p ^ (-(7/8 : ℝ))
  have hL : 0 ≤ L := mul_nonneg (Real.log_nonneg hp₁) (Real.rpow_nonneg hp₀.le _)
  have hZX : ‖Z - X‖ ≤ L * ‖v - β‖ := twist_lipschitz hp₁ hu hβ hv
  have hZY : ‖Z - Y‖ ≤ L * ‖u - α‖ := by
    change ‖twist p u v - twist p v α‖ ≤ _
    rw [shift_swap p u v]
    exact twist_lipschitz hp₁ hv hα hu
  have hbase := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 2) hp
    (by norm_num : -(7/8 : ℝ) ≤ 0)
  have hden (w : ℂ) (hw : ‖w‖ ≤ p ^ (-(7/8 : ℝ))) : gap ≤ ‖1 - w‖ := by
    have ht := norm_add_le (1-w) w
    rw [sub_add_cancel, norm_one] at ht
    dsimp [gap]
    linarith [hw.trans hbase]
  have hX := hden X (twist_norm hp₁ hu hβ)
  have hY := hden Y (twist_norm hp₁ hv hα)
  have hprod := mul_le_mul hZX hZY (norm_nonneg _) (mul_nonneg hL (norm_nonneg _))
  have hsquare := mul_le_mul hX hY gap_pos.le (norm_nonneg _)
  have hpow : p ^ (-(7/8 : ℝ)) * p ^ (-(7/8 : ℝ)) = p ^ (-(7/4 : ℝ)) := by
    rw [← Real.rpow_add hp₀] <;> norm_num
  change ‖residual X Y Z - 1‖ ≤ _
  simp only [residual_sub_one (norm_pos_iff.mp (gap_pos.trans_le hX))
    (norm_pos_iff.mp (gap_pos.trans_le hY)), norm_div, norm_neg, norm_mul]
  calc
    _ ≤ (‖Z-X‖ * ‖Z-Y‖) / (gap * gap) :=
      div_le_div_of_nonneg_left (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (mul_pos gap_pos gap_pos) hsquare
    _ ≤ ((L * ‖v-β‖) * (L * ‖u-α‖)) / (gap * gap) :=
      div_le_div_of_nonneg_right hprod (mul_nonneg gap_pos.le gap_pos.le)
    _ = _ := by unfold majorant; dsimp [L]; rw [← hpow]; ring

theorem finite_product_error {ι : Type*} (S : Finset ι) (f : ι → ℂ) (g : ι → ℝ)
    (hg : ∀ i ∈ S, ‖f i - 1‖ ≤ g i) :
    ‖(∏ i ∈ S, f i) - 1‖ ≤ Real.exp (∑ i ∈ S, g i) - 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    have hS := ih (fun j hj => hg j (Finset.mem_insert_of_mem hj))
    have hi' := hg i (Finset.mem_insert_self i S)
    let P := ∏ j ∈ S, f j
    let B := ∑ j ∈ S, g j
    change ‖P - 1‖ ≤ Real.exp B - 1 at hS
    have hP : ‖P‖ ≤ Real.exp B := by
      have ht := norm_add_le (P - 1) (1 : ℂ)
      rw [sub_add_cancel, norm_one] at ht
      linarith
    have hprod := mul_le_mul hi' hP (norm_nonneg P) ((norm_nonneg _).trans hi')
    have hexp := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (g i)) (Real.exp_pos B).le
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Real.exp_add]
    change ‖f i * P - 1‖ ≤ Real.exp (g i) * Real.exp B - 1
    calc
      _ = ‖(f i - 1) * P + (P - 1)‖ := by congr 1 <;> ring
      _ ≤ ‖(f i - 1) * P‖ + ‖P - 1‖ := norm_add_le _ _
      _ ≤ _ := by rw [norm_mul]; nlinarith only [hprod, hS, hexp]

theorem log_sq_mul_bound {p : ℝ} (hp : 1 ≤ p) :
    (Real.log p)^2 * p ^ (-(7/4 : ℝ)) ≤ 64 * p ^ (-(3/2 : ℝ)) := by
  have hp₀ : 0 < p := by linarith
  have he := Real.add_one_le_exp (Real.log p * (1/8))
  rw [← Real.rpow_def_of_pos hp₀] at he
  have hl : Real.log p ≤ 8 * p ^ (1/8 : ℝ) := by linarith
  have hs := mul_self_le_mul_self (Real.log_nonneg hp) hl
  calc
    _ ≤ ((8 * p ^ (1/8 : ℝ)) * (8 * p ^ (1/8 : ℝ))) * p ^ (-(7/4 : ℝ)) := by
      simpa only [pow_two] using
        mul_le_mul_of_nonneg_right hs (Real.rpow_nonneg hp₀.le (-(7/4 : ℝ)))
    _ = 64 * (p ^ (1/8 : ℝ) * p ^ (1/8 : ℝ) * p ^ (-(7/4 : ℝ))) := by ring
    _ = _ := by rw [← Real.rpow_add hp₀, ← Real.rpow_add hp₀] <;> norm_num

theorem majorant_nonneg (n : ℕ) : 0 ≤ majorant n :=
  div_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (sq_nonneg _)

theorem summable_majorant : Summable (fun n : ℕ => majorant n) := by
  have hs : Summable (fun n : ℕ => (64 / gap^2) * (n : ℝ) ^ (-(3/2 : ℝ))) :=
    (Real.summable_nat_rpow.mpr (by norm_num : -(3/2 : ℝ) < -1)).mul_left _
  apply Summable.of_nonneg_of_le majorant_nonneg _ hs
  intro n
  cases n with
  | zero => norm_num [majorant, Real.zero_rpow]
  | succ n =>
    have hp : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ n + 1 by omega)
    calc
      _ ≤ (64 * (((n + 1 : ℕ) : ℝ) ^ (-(3/2 : ℝ)))) / gap^2 :=
        div_le_div_of_nonneg_right (log_sq_mul_bound hp) (sq_nonneg _)
      _ = _ := by ring

theorem product_control {ι : Type*} (f : ι → ℂ) (g : ι → ℝ) {B : ℝ}
    (hg : HasSum g B) (hg₀ : ∀ i, 0 ≤ g i) (hlocal : ∀ i, ‖f i - 1‖ ≤ g i) :
    HasProd f (∏' i, f i) ∧ ‖(∏' i, f i) - 1‖ ≤ Real.exp B - 1 ∧
      ∀ s : Finset ι, ‖(∏' i, f i) - ∏ i ∈ s, f i‖ ≤
        (Real.exp (B - ∑ i ∈ s, g i) - 1) * Real.exp B := by
  classical
  let P := fun s : Finset ι => ∏ i ∈ s, f i
  let G := fun s : Finset ι => ∑ i ∈ s, g i
  let E := fun s : Finset ι => (Real.exp (B - G s) - 1) * Real.exp B
  have herr (s : Finset ι) : ‖P s - 1‖ ≤ Real.exp (G s) - 1 :=
    finite_product_error s f g (fun i _ => hlocal i)
  have hsum (s : Finset ι) : G s ≤ B := by
    rw [← hg.tsum_eq]
    exact hg.summable.sum_le_tsum s (fun i _ => hg₀ i)
  have hbound (s : Finset ι) : ‖P s - 1‖ ≤ Real.exp B - 1 :=
    (herr s).trans (sub_le_sub_right (Real.exp_le_exp.mpr (hsum s)) 1)
  have hnorm (s : Finset ι) : ‖P s‖ ≤ Real.exp B := by
    have h := norm_add_le (P s - 1) (1 : ℂ)
    rw [sub_add_cancel, norm_one] at h
    linarith [hbound s]
  have hinc (s t : Finset ι) (hst : s ⊆ t) : dist (P t) (P s) ≤ E s := by
    have hs : G (t \ s) + G s = G t := Finset.sum_sdiff hst
    have hd : G (t \ s) ≤ B - G s := by linarith [hsum t]
    have he : ‖P (t \ s) - 1‖ ≤ Real.exp (B - G s) - 1 :=
      (herr _).trans (sub_le_sub_right (Real.exp_le_exp.mpr hd) 1)
    calc
      dist (P t) (P s) = ‖(P (t \ s) - 1) * P s‖ := by
        rw [dist_eq_norm, sub_one_mul, show P (t \ s) * P s = P t from Finset.prod_sdiff hst]
      _ = ‖P (t \ s) - 1‖ * ‖P s‖ := norm_mul _ _
      _ ≤ E s := mul_le_mul he (hnorm s) (norm_nonneg _) ((norm_nonneg _).trans he)
  have hG : Tendsto G atTop (𝓝 B) := hg
  have hsub : Tendsto (fun s => B - G s) atTop (𝓝 (B - B)) :=
    tendsto_const_nhds.sub hG
  have hExp : Tendsto (fun s => Real.exp (B - G s)) atTop (𝓝 (Real.exp (B-B))) :=
    (Real.continuous_exp.tendsto _).comp hsub
  have hE : Tendsto E atTop (𝓝 0) := by
    simpa [E] using (hExp.sub_const 1).mul_const (Real.exp B)
  have hc : CauchySeq P := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    have hsmall : ∀ᶠ s in atTop, E s < ε / 2 :=
      hE.eventually (gt_mem_nhds (half_pos hε))
    obtain ⟨s, hs⟩ := eventually_atTop.mp hsmall
    refine ⟨s, fun m hm n hn => ?_⟩
    calc
      dist (P m) (P n) ≤ dist (P m) (P s) + dist (P n) (P s) := by
        rw [dist_comm (P n) (P s)]
        exact dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add ((hinc s m hm).trans_lt (hs s le_rfl))
        ((hinc s n hn).trans_lt (hs s le_rfl))
      _ = ε := add_halves _
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hc
  have hm : Multipliable f := ⟨a, ha⟩
  have ht : Tendsto P atTop (𝓝 (∏' i, f i)) := hm.hasProd
  refine ⟨hm.hasProd, le_of_tendsto ((ht.sub_const 1).norm) (Eventually.of_forall hbound), ?_⟩
  intro s
  apply le_of_tendsto ((ht.sub_const (P s)).norm)
  filter_upwards [eventually_ge_atTop s] with t hst
  simpa only [dist_eq_norm] using hinc s t hst

theorem exp_mul_error {δ B : ℝ} (hδ : 0 ≤ δ) (h₁ : δ ≤ 1) (hB : 0 ≤ B) :
    Real.exp (δ * B) - 1 ≤ δ * (B * Real.exp B) := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(δ * B)))
    (Real.exp_pos (δ * B)).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  have hδB : δ * B ≤ B := by simpa using mul_le_mul_of_nonneg_right h₁ hB
  calc
    _ ≤ (δ * B) * Real.exp (δ * B) := by nlinarith only [h]
    _ ≤ (δ * B) * Real.exp B :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hδB) (mul_nonneg hδ hB)
    _ = _ := mul_assoc _ _ _

def B : ℝ := ∑' p : Nat.Primes, majorant (p.val : ℝ)

def arithmetic (u v α β : ℂ) : ℂ := ∏' p : Nat.Primes, factor (p.val : ℝ) u v α β

theorem B_nonneg : 0 ≤ B := tsum_nonneg fun p => majorant_nonneg p.val

private theorem diff_le {x y : ℂ} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖x-y‖ ≤ 2*r := (norm_sub_le _ _).trans (by linarith)

theorem arithmetic_bilinear {u v α β : ℂ}
    (hu : ‖u‖ ≤ 1/16) (hv : ‖v‖ ≤ 1/16) (hα : ‖α‖ ≤ 1/16) (hβ : ‖β‖ ≤ 1/16) :
    HasProd (fun p : Nat.Primes => factor (p.val : ℝ) u v α β) (arithmetic u v α β) ∧
      ‖arithmetic u v α β - 1‖ ≤ (‖u-α‖ * ‖v-β‖) * (B * Real.exp B) := by
  let δ := ‖u-α‖ * ‖v-β‖
  have hδ : 0 ≤ δ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have h₁ : δ ≤ 1 := (mul_le_mul (diff_le hu hα) (diff_le hv hβ) (norm_nonneg _)
    (by norm_num : (0:ℝ) ≤ 2*(1/16))).trans (by norm_num)
  have hs : Summable (fun p : Nat.Primes => majorant (p.val : ℝ)) := by
    first | exact summable_majorant.subtype _ | exact summable_majorant.comp_injective Subtype.val_injective
  have hg : HasSum (fun p : Nat.Primes => majorant (p.val : ℝ)) B := hs.hasSum
  obtain ⟨hp, he, _⟩ := product_control (fun p : Nat.Primes => factor (p.val : ℝ) u v α β)
    (fun p => δ * majorant (p.val : ℝ)) (hg.mul_left δ)
    (fun p => mul_nonneg hδ (majorant_nonneg p.val))
    (fun p => factor_error (by exact_mod_cast p.property.two_le) hu hv hα hβ)
  exact ⟨hp, he.trans (exp_mul_error hδ h₁ B_nonneg)⟩

theorem scaled_error {L R : ℝ} (hL : 0 < L) (hR : 0 ≤ R) (hLR : 16*R ≤ L)
    {u v α β : ℂ} (hu : ‖u‖ ≤ R/L) (hv : ‖v‖ ≤ R/L)
    (hα : ‖α‖ ≤ R/L) (hβ : ‖β‖ ≤ R/L) :
    ‖arithmetic u v α β - 1‖ ≤ (4*R^2*(B*Real.exp B)) / L^2 := by
  have hr : R/L ≤ 1/16 := (div_le_iff₀ hL).mpr (by linarith)
  have h := (arithmetic_bilinear (hu.trans hr) (hv.trans hr) (hα.trans hr) (hβ.trans hr)).2
  have hd := mul_le_mul (diff_le hu hα) (diff_le hv hβ) (norm_nonneg _)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (div_nonneg hR hL.le))
  calc
    _ ≤ _ := h
    _ ≤ (2*(R/L)*(2*(R/L))) * (B*Real.exp B) :=
      mul_le_mul_of_nonneg_right hd (mul_nonneg B_nonneg (Real.exp_pos B).le)
    _ = _ := by field_simp [hL.ne'] <;> ring

end
end MollifierDiagonal
```
