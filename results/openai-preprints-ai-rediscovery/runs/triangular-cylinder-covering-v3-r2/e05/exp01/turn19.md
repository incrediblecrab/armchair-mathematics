```lean
namespace AffineShift

open MeasureTheory Set
open scoped ENNReal

theorem interval_periodize (f : ℝ → ℝ≥0∞) (hf : Measurable f) (a : ℝ) :
    (∫⁻ x in Ico (0 : ℝ) 1, ∑' k : ℤ, f (x + (a + k))) = ∫⁻ y, f y := by
  let J (k : ℤ) := Ico (a + k) (a + k + 1)
  have hJ (k : ℤ) : MeasurableSet (J k) := measurableSet_Ico
  have hm (k : ℤ) : Measurable (fun x : ℝ => f (x + (a + k))) := hf.comp (by fun_prop)
  have shift (t : ℝ) :
      (∫⁻ x in Ico (0 : ℝ) 1, f (x + t)) = ∫⁻ y in Ico t (t+1), f y := by
    have ind : (Ico (0 : ℝ) 1).indicator (fun z => f (z+t)) =
        fun x => (Ico t (t+1)).indicator f (x+t) := by
      funext x
      have he : x+t ∈ Ico t (t+1) ↔ x ∈ Ico (0 : ℝ) 1 := by
        simp only [mem_Ico]
        constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
      by_cases hx : x ∈ Ico (0 : ℝ) 1
      · simp [hx, he.mpr hx]
      · simp [hx, he.not.mpr hx]
    have hmp : MeasurePreserving (fun x : ℝ => x+t) volume volume :=
      measurePreserving_add_right volume t
    rw [← lintegral_indicator measurableSet_Ico, ind, ← lintegral_indicator measurableSet_Ico]
    exact hmp.lintegral_comp (hf.indicator measurableSet_Ico)
  have step {i j : ℤ} (h : i < j) : (i : ℝ)+1 ≤ j := by
    exact_mod_cast (show i+1 ≤ j by omega)
  have hd : Pairwise (fun i j : ℤ => Disjoint (J i) (J j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hx hy
    change a+i ≤ x ∧ x < a+i+1 at hx
    change a+j ≤ x ∧ x < a+j+1 at hy
    rcases lt_or_gt_of_ne hij with h | h
    · linarith only [step h, hx.2, hy.1]
    · linarith only [step h, hy.2, hx.1]
  have hu : (⋃ k : ℤ, J k) = univ := by
    apply eq_univ_of_forall
    intro x
    refine mem_iUnion.mpr ⟨⌊x-a⌋, ?_⟩
    constructor
    · linarith only [Int.floor_le (x-a)]
    · linarith only [Int.lt_floor_add_one (x-a)]
  calc
    _ = ∑' k : ℤ, ∫⁻ x in Ico (0 : ℝ) 1, f (x+(a+k)) :=
      lintegral_tsum (fun k => (hm k).aemeasurable)
    _ = ∑' k : ℤ, ∫⁻ x in J k, f x := tsum_congr fun k => shift (a+k)
    _ = ∫⁻ x in ⋃ k : ℤ, J k, f x := by
      symm
      apply lintegral_iUnion <;> assumption
    _ = _ := by rw [hu, Measure.restrict_univ]

theorem square_periodize (B : Set (ℝ × ℝ)) (hB : MeasurableSet B) (a b : ℝ) :
    (∫⁻ x in Ico (0 : ℝ) 1, ∫⁻ y in Ico (0 : ℝ) 1,
      ∑' i : ℤ, ∑' j : ℤ,
        B.indicator (fun _ => (1 : ℝ≥0∞)) (x+(a+i),y+(b+j))) = volume B := by
  let f : (ℝ × ℝ) → ℝ≥0∞ := B.indicator (fun _ => 1)
  have hf : Measurable f := measurable_const.indicator hB
  have hslice (s : ℝ) : Measurable (fun y : ℝ => f (s,y)) :=
    hf.comp (by fun_prop)
  have hm (x : ℝ) (i : ℤ) : Measurable (fun y : ℝ =>
      ∑' j : ℤ, f (x+(a+i),y+(b+j))) := by
    have hj (j : ℤ) : Measurable (fun y : ℝ => f (x+(a+i),y+(b+j))) :=
      (hslice _).comp (by fun_prop)
    exact Measurable.tsum hj
  let g (s : ℝ) := ∫⁻ y : ℝ, f (s,y)
  have hg : Measurable g := hf.lintegral_prod_right'
  have innerEq (x : ℝ) :
      (∫⁻ y in Ico (0 : ℝ) 1, ∑' i : ℤ, ∑' j : ℤ, f (x+(a+i),y+(b+j))) =
        ∑' i : ℤ, g (x+(a+i)) := by
    rw [lintegral_tsum fun i => (hm x i).aemeasurable]
    apply tsum_congr
    intro i
    exact interval_periodize _ (hslice (x+(a+i))) b
  change (∫⁻ x in Ico (0 : ℝ) 1, ∫⁻ y in Ico (0 : ℝ) 1,
    ∑' i : ℤ, ∑' j : ℤ, f (x+(a+i),y+(b+j))) = _
  calc
    _ = ∫⁻ x in Ico (0 : ℝ) 1, ∑' i : ℤ, g (x+(a+i)) := by simp_rw [innerEq]
    _ = ∫⁻ x : ℝ, g x := interval_periodize g hg a
    _ = ∫⁻ p, f p ∂(volume.prod volume) := (lintegral_prod f hf.aemeasurable).symm
    _ = volume B := by
      change (∫⁻ p : ℝ × ℝ, B.indicator (fun _ => (1 : ℝ≥0∞)) p) = _
      simp [lintegral_indicator hB]

theorem sheared_line_expectation (B : Set (ℝ × ℝ)) (hB : MeasurableSet B)
    (a b : ℝ → ℝ) :
    (∫⁻ s in Ico (0 : ℝ) 1, ∫⁻ x in Ico (0 : ℝ) 1, ∫⁻ y in Ico (0 : ℝ) 1,
      ∑' i : ℤ, ∑' j : ℤ,
        B.indicator (fun _ => (1 : ℝ≥0∞)) (x+(a s+i),y+(b s+j))) = volume B := by
  simp_rw [square_periodize B hB]
  simp [Real.volume_Ico]

noncomputable def rise (x y : ℝ) : ℕ := if x < y then 1 else 0
noncomputable def level (x y z : ℝ) : ℕ := 21 - rise x y - rise y z
def target (N : ℕ) : ℕ := (N+2)^2 / 4

theorem level_values (x y z : ℝ) :
    level x y z = 19 ∨ level x y z = 20 ∨ level x y z = 21 := by
  by_cases a : x < y <;> by_cases b : y < z <;> norm_num [level, rise, a, b]

theorem shifted_sites (x y z : ℝ) (hx : x ∈ Ico (0 : ℝ) 1)
    (hy : y ∈ Ico (0 : ℝ) 1) (hz : z ∈ Ico (0 : ℝ) 1)
    (a b c d : ℕ) (hs : a+b+c+d = level x y z) :
    let i := b+c+d+rise x y+rise y z
    let j := c+d+rise y z
    0 ≤ (d : ℝ)+z ∧ (d : ℝ)+z ≤ (j : ℝ)+y ∧
      (j : ℝ)+y ≤ (i : ℝ)+x ∧ (i : ℝ)+x ≤ 22 := by
  have seam (u v : ℝ) (hu : u ∈ Ico (0 : ℝ) 1) (hv : v ∈ Ico (0 : ℝ) 1) :
      v ≤ (rise u v : ℝ)+u := by
    by_cases h : u < v
    · simp [rise,h]
      linarith [hu.1,hv.2]
    · simpa [rise,h] using le_of_not_gt h
  have hsum : a+b+c+d+rise x y+rise y z = 21 := by
    by_cases h : x < y <;> by_cases k : y < z <;>
      simp [level,rise,h,k] at hs ⊢ <;> omega
  have hreal : (a : ℝ)+b+c+d+rise x y+rise y z = 21 := by exact_mod_cast hsum
  dsimp only
  push_cast
  refine ⟨by linarith [hz.1, Nat.cast_nonneg (α := ℝ) d], ?_, ?_, ?_⟩
  · linarith only [seam y z hy hz, Nat.cast_nonneg (α := ℝ) c]
  · linarith only [seam x y hx hy, Nat.cast_nonneg (α := ℝ) b]
  · linarith only [hreal, hx.2, Nat.cast_nonneg (α := ℝ) a]

theorem target_slice (y : ℝ) (hy : y ∈ Ico (0 : ℝ) 1) :
    (∫⁻ x in Ico (0 : ℝ) 1, ∫⁻ z in Ico (0 : ℝ) 1,
      (target (level x y z) : ℝ≥0∞)) = 121 := by
  let μ : Measure ℝ := volume.restrict (Ico (0 : ℝ) 1)
  have hu : μ univ = 1 := by simp [μ, Real.volume_Ico]
  let g : ℝ → ℝ≥0∞ := (Ici y).indicator (fun _ => 11)
  let j : ℝ → ℝ≥0∞ := (Iic y).indicator (fun _ => 11)
  have hg : Measurable g := measurable_const.indicator measurableSet_Ici
  have val (x z : ℝ) : (target (level x y z) : ℝ≥0∞) = 110 + g x + j z := by
    by_cases a : x < y <;> by_cases b : y < z <;>
      norm_num [target, level, rise, a, b, g, j, Set.indicator, mem_Ici, mem_Iic, ← not_lt, a, b]
  have hμg : μ (Ici y) = ENNReal.ofReal (1-y) := by
    rw [show μ (Ici y) = volume (Ici y ∩ Ico (0 : ℝ) 1) from
      Measure.restrict_apply measurableSet_Ici]
    have he : Ici y ∩ Ico (0 : ℝ) 1 = Ico y 1 := by
      ext x
      exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,hy.1.trans h.1,h.2⟩⟩
    rw [he, Real.volume_Ico]
  have hμj : μ (Iic y) = ENNReal.ofReal y := by
    rw [show μ (Iic y) = volume (Iic y ∩ Ico (0 : ℝ) 1) from
      Measure.restrict_apply measurableSet_Iic]
    have he : Iic y ∩ Ico (0 : ℝ) 1 = Icc 0 y := by
      ext x
      exact ⟨fun h => ⟨h.2.1,h.1⟩, fun h => ⟨h.2,h.1,h.2.trans_lt hy.2⟩⟩
    rw [he, Real.volume_Icc, sub_zero]
  have ig : (∫⁻ x, g x ∂μ) = 11 * ENNReal.ofReal (1-y) := by
    simp [g, lintegral_indicator measurableSet_Ici, hμg]
  have ij : (∫⁻ z, j z ∂μ) = 11 * ENNReal.ofReal y := by
    simp [j, lintegral_indicator measurableSet_Iic, hμj]
  have innerEq (x : ℝ) :
      (∫⁻ z, 110 + g x + j z ∂μ) = 110 + g x + 11 * ENNReal.ofReal y := by
    rw [lintegral_add_left measurable_const]
    simp [hu, ij]
  change (∫⁻ x, ∫⁻ z, (target (level x y z) : ℝ≥0∞) ∂μ ∂μ) = _
  simp_rw [val, innerEq]
  rw [lintegral_add_left (measurable_const.add hg), lintegral_add_left measurable_const]
  simp only [lintegral_const, hu, mul_one, ig]
  calc
    _ = 110 + 11 * (ENNReal.ofReal (1-y) + ENNReal.ofReal y) := by ring
    _ = 121 := by
      rw [← ENNReal.ofReal_add (sub_nonneg.mpr hy.2.le) hy.1, sub_add_cancel]
      norm_num

theorem target_expectation :
    (∫⁻ y in Ico (0 : ℝ) 1, ∫⁻ x in Ico (0 : ℝ) 1, ∫⁻ z in Ico (0 : ℝ) 1,
      (target (level x y z) : ℝ≥0∞)) = 121 := by
  calc
    _ = ∫⁻ _ in Ico (0 : ℝ) 1, (121 : ℝ≥0∞) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
        (measurableSet_Ico : MeasurableSet (Ico (0 : ℝ) 1))] with y hy
      exact target_slice y hy
    _ = 121 := by simp [Real.volume_Ico]

theorem affine_line_cost {ι : Type*} [Fintype ι]
    (D V : ℝ) (hD : 0 < D) (hV : 0 ≤ V) (w d A n : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hA : ∀ i, 0 ≤ A i)
    (hcount : 121 ≤ ∑ i, w i * n i)
    (hproj : ∀ i, (6*V) * n i ≤ 484 * d i * A i)
    (hprice : ∀ i, w i * d i ≤ D) :
    (3*V)/(2*D) ≤ ∑ i, A i := by
  have local_bound (i : ι) : 6*V*(w i*n i) ≤ (484*D)*A i := by
    have hp := mul_le_mul_of_nonneg_left (hproj i) (hw i)
    have hq := mul_le_mul_of_nonneg_right (hprice i) (hA i)
    linarith only [show 6*V*(w i*n i) ≤ 484*(w i*d i*A i) by
                     convert hp using 1 <;> ring, hq]
  have H := Finset.sum_le_sum (s := Finset.univ) (fun i _ => local_bound i)
  rw [← Finset.mul_sum, ← Finset.mul_sum] at H
  apply (div_le_iff₀ (by positivity : 0 < 2*D)).2
  linarith only [H, mul_le_mul_of_nonneg_left hcount (show 0 ≤ 6*V by positivity)]

end AffineShift
```
