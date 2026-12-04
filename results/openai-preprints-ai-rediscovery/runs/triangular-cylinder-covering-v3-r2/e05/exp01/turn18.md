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
    first | exact Measurable.tsum hj | fun_prop
  let g (s : ℝ) := ∫⁻ y : ℝ, f (s,y)
  have hg : Measurable g := by
    first | exact hf.lintegral_prod_right | exact hf.lintegral_prod_right' | dsimp [g]; fun_prop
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

def rise (x y : ℝ) : ℕ := if x < y then 1 else 0
def level (x y z : ℝ) : ℕ := 21 - rise x y - rise y z
def target (N : ℕ) : ℕ := (N+2)^2 / 4

theorem level_values (x y z : ℝ) :
    level x y z = 19 ∨ level x y z = 20 ∨ level x y z = 21 := by
  by_cases a : x < y <;> by_cases b : y < z <;> norm_num [level, rise, a, b]

theorem paired_target (x y z : ℝ) :
    242 ≤ target (level x y z) + target (level z y x) := by
  unfold target level rise
  split_ifs <;> norm_num <;> linarith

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

end AffineShift
```
