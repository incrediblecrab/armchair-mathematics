import Mathlib

open scoped BigOperators

namespace Problem

abbrev Cube (ι : Type*) := ι → Bool

def sign (b : Bool) : ℝ := if b then -1 else 1

noncomputable def average {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  (Fintype.card α : ℝ)⁻¹ * ∑ x, f x

noncomputable def character {ι : Type*} (s : Finset ι) (x : Cube ι) : ℝ :=
  ∏ i ∈ s, sign (x i)

noncomputable def fourierCoeff {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) (s : Finset ι) : ℝ := by
  classical
  exact average (fun x => f x * character s x)

noncomputable def fourierDegree {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun s : Finset ι => fourierCoeff f s ≠ 0)).sup Finset.card

def IsBoolean {α : Type*} (f : α → ℝ) : Prop :=
  ∀ x, f x = -1 ∨ f x = 1

noncomputable def singletonSum {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) : ℝ :=
  ∑ i, fourierCoeff f {i}

def P : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, ∀ f : Cube (Fin n) → ℝ, IsBoolean f →
    singletonSum f ≤ C * Real.sqrt (fourierDegree f)


set_option maxHeartbeats 0
set_option maxRecDepth 32768

def sixPopAux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, t => t % 2 + sixPopAux n (t / 2)

def sixSize (t : Fin 64) : ℕ := sixPopAux 6 t.val
def sixW (t : Fin 64) : ℤ := 3 ^ (6 - sixSize t)
def sixLayer (r : ℕ) (t : Fin 64) : ℤ := if sixSize t = r then 1 else 0
def sixMono (s t : Fin 64) : ℤ :=
  if sixSize s ≤ 3 ∧ (s.val &&& t.val) = s.val then 1 else 0
def sixDot (v g : Fin 64 → ℤ) : ℤ := ∑ t, v t * g t

def sixSlope (i : Fin 6) (t : Fin 64) : ℤ :=
  if t.val.testBit i.val then sixW t else -((3 : ℤ) ^ (5 - sixSize t))
def sixEps (e : Fin 64) (i : Fin 6) : ℤ := if e.val.testBit i.val then -1 else 1
def sixDir (e t : Fin 64) : ℤ := ∑ i, sixEps e i * sixSlope i t

private def sixK₁ (t : Fin 64) : ℤ :=
  sixW t - 64 * sixLayer 6 t - 1152 * sixLayer 0 t - 192 * sixLayer 2 t
private def sixK₂ (t : Fin 64) : ℤ :=
  sixLayer 4 t + 8 * sixLayer 1 t - 3 * sixLayer 6 t -
    3 * sixLayer 2 t - 15 * sixLayer 0 t

private theorem six_columns : ∀ s : Fin 64,
    sixDot sixK₁ (sixMono s) = 0 ∧ sixDot sixK₂ (sixMono s) = 0 := by decide

private theorem six_ann (v c g : Fin 64 → ℤ)
    (hg : ∀ t, g t = ∑ s, c s * sixMono s t)
    (hv : ∀ s, sixDot v (sixMono s) = 0) : sixDot v g = 0 := by
  calc
    sixDot v g = ∑ t, ∑ s, c s * (v t * sixMono s t) := by
      unfold sixDot
      apply Finset.sum_congr rfl
      intro t _
      rw [hg t, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      ring
    _ = ∑ s, ∑ t, c s * (v t * sixMono s t) := Finset.sum_comm
    _ = ∑ s, c s * sixDot v (sixMono s) := by simp only [sixDot, Finset.mul_sum]
    _ = 0 := by simp [hv]

theorem six_layer_restrictions (c g : Fin 64 → ℤ)
    (hg : ∀ t, g t = ∑ s, c s * sixMono s t)
    (hbits : ∀ t, 0 ≤ g t ∧ g t ≤ 1) (hb : sixDot sixW g = 1024) :
    1 ≤ sixDot (sixLayer 1) g ∧ sixDot (sixLayer 2) g = 5 := by
  have h₁ : sixDot sixW g - 64 * sixDot (sixLayer 6) g -
      1152 * sixDot (sixLayer 0) g - 192 * sixDot (sixLayer 2) g = 0 := by
    simpa only [sixDot, sixK₁, sub_mul, mul_assoc, Finset.sum_sub_distrib,
      ← Finset.mul_sum] using six_ann sixK₁ c g hg (fun s => (six_columns s).1)
  have h₂ : sixDot (sixLayer 4) g + 8 * sixDot (sixLayer 1) g -
      3 * sixDot (sixLayer 6) g - 3 * sixDot (sixLayer 2) g -
      15 * sixDot (sixLayer 0) g = 0 := by
    simpa only [sixDot, sixK₂, add_mul, sub_mul, mul_assoc, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum] using
      six_ann sixK₂ c g hg (fun s => (six_columns s).2)
  have cap (r : ℕ) : 0 ≤ sixDot (sixLayer r) g ∧
      sixDot (sixLayer r) g ≤ ∑ t, sixLayer r t := by
    have hn (t : Fin 64) : 0 ≤ sixLayer r t := by unfold sixLayer; split <;> decide
    unfold sixDot
    constructor
    · exact Finset.sum_nonneg fun t _ => mul_nonneg (hn t) (hbits t).1
    · apply Finset.sum_le_sum
      intro t _
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hbits t).2 (hn t)
  have sizes : (∑ t, sixLayer 4 t) = 15 ∧ (∑ t, sixLayer 6 t) = 1 := by decide
  have h4 := (cap 4).2.trans_eq sizes.1
  have h6 := (cap 6).2.trans_eq sizes.2
  have hn6 := (cap 6).1
  have hn0 := (cap 0).1
  have hn2 := (cap 2).1
  have lo : 15 ≤ 3 * (6 * sixDot (sixLayer 0) g + sixDot (sixLayer 2) g) := by
    linarith only [hb, h₁, h6]
  have hi : 3 * (6 * sixDot (sixLayer 0) g + sixDot (sixLayer 2) g) ≤ 16 := by
    linarith only [hb, h₁, hn6]
  omega

private def sixC (e : Fin 64) : ℤ := if sixSize e % 2 = 0 then 2 else 4
private def sixS (e : Fin 64) : ℤ := if sixSize e ≤ 1 then 972 else 0
private def sixR (e : Fin 64) : ℤ := if sixSize e = 3 then 324 else 0
private def sixD (e t : Fin 64) : ℤ :=
  3 * sixDir e t - sixC e * sixW t +
    sixS e * sixLayer 1 t + sixR e * sixLayer 2 t

private theorem six_cut_certificate : ∀ e : Fin 64,
    (∑ t, max (sixD e t) 0) + sixC e * 1024 - sixS e - sixR e * 5 ≤ 5304 := by
  decide

theorem six_signed_cut (e : Fin 64) (c g : Fin 64 → ℤ)
    (hg : ∀ t, g t = ∑ s, c s * sixMono s t)
    (hbits : ∀ t, 0 ≤ g t ∧ g t ≤ 1) (hb : sixDot sixW g = 1024) :
    sixDot (sixDir e) g ≤ 1768 := by
  obtain ⟨hs, hp⟩ := six_layer_restrictions c g hg hbits hb
  have h : sixDot (sixD e) g ≤ ∑ t, max (sixD e t) 0 := by
    unfold sixDot
    apply Finset.sum_le_sum
    intro t _
    calc
      sixD e t * g t ≤ max (sixD e t) 0 * g t :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (hbits t).1
      _ ≤ max (sixD e t) 0 * 1 :=
        mul_le_mul_of_nonneg_left (hbits t).2 (le_max_right _ _)
      _ = _ := mul_one _
  have hh : 3 * sixDot (sixDir e) g - sixC e * sixDot sixW g +
      sixS e * sixDot (sixLayer 1) g + sixR e * sixDot (sixLayer 2) g ≤
      ∑ t, max (sixD e t) 0 := by
    simpa only [sixDot, sixD, sub_mul, add_mul, mul_assoc, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum] using h
  rw [hb, hp] at hh
  have hn : 0 ≤ sixS e := by unfold sixS; split <;> decide
  have hm := mul_le_mul_of_nonneg_left hs hn
  linarith only [hh, six_cut_certificate e, hm]

private theorem six_realize : ∀ a b c d f h : Bool, ∃ e : Fin 64,
    e.val.testBit 0 = a ∧ e.val.testBit 1 = b ∧ e.val.testBit 2 = c ∧
    e.val.testBit 3 = d ∧ e.val.testBit 4 = f ∧ e.val.testBit 5 = h := by decide

theorem six_absolute_cut (c g : Fin 64 → ℤ)
    (hg : ∀ t, g t = ∑ s, c s * sixMono s t)
    (hbits : ∀ t, 0 ≤ g t ∧ g t ≤ 1) (hb : sixDot sixW g = 1024) :
    (∑ i, |sixDot (sixSlope i) g|) ≤ 1768 := by
  let b (i : Fin 6) : Bool := decide (sixDot (sixSlope i) g < 0)
  obtain ⟨e,h0,h1,h2,h3,h4,h5⟩ := six_realize (b 0) (b 1) (b 2) (b 3) (b 4) (b 5)
  have he (i : Fin 6) : e.val.testBit i.val = b i := by fin_cases i <;> assumption
  calc
    (∑ i, |sixDot (sixSlope i) g|) = ∑ i, sixEps e i * sixDot (sixSlope i) g := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : sixDot (sixSlope i) g < 0
      · simp [sixEps, he, b, h, abs_of_neg h]
      · simp [sixEps, he, b, h, abs_of_nonneg (le_of_not_gt h)]
    _ = ∑ i, ∑ t, sixEps e i * (sixSlope i t * g t) := by
      simp only [sixDot, Finset.mul_sum]
    _ = ∑ t, ∑ i, sixEps e i * (sixSlope i t * g t) := Finset.sum_comm
    _ = sixDot (sixDir e) g := by simp only [sixDot, sixDir, Finset.sum_mul, mul_assoc]
    _ ≤ 1768 := six_signed_cut e c g hg hbits hb



end Problem
