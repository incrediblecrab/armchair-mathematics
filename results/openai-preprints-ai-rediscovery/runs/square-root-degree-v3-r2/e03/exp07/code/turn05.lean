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


namespace NineBitRepair

abbrev Point := Finset (Fin 9)
abbrev Row := Fin 5 × Fin 6

def heavy : Point := {0, 1, 2, 3}
def light : Point := {4, 5, 6, 7, 8}

def cost (s : Point) : ℕ := 4 * (s ∩ heavy).card + (s ∩ light).card

def pts : Point ≃ Cube (Fin 9) where
  toFun t i := decide (i ∈ t)
  invFun x := Finset.univ.filter (fun i => x i = true)
  left_inv t := by ext i; simp
  right_inv x := by funext i; cases h : x i <;> simp [h]

def sg (t : Point) (i : Fin 9) : ℤ := if i ∈ t then -1 else 1
def ch (t s : Point) : ℤ := ∏ i ∈ s, sg t i

theorem sg_cast (t : Point) (i : Fin 9) : (sg t i : ℝ) = sign (pts t i) := by
  by_cases h : i ∈ t <;> simp [sg, sign, pts, h]

theorem ch_cast (t s : Point) : (ch t s : ℝ) = character s (pts t) := by
  simp [ch, character, sg_cast]

def form (x : Cube (Fin 9)) : ℝ :=
  2 * (∑ i ∈ heavy, sign (x i)) + ∑ i ∈ light, sign (x i)

def score (t : Point) : ℤ :=
  2 * (∑ i ∈ heavy, sg t i) + ∑ i ∈ light, sg t i

theorem score_cast (t : Point) : (score t : ℝ) = form (pts t) := by
  simp [score, form, sg_cast]

private theorem lift_sum [Fintype (Cube (Fin 9))] (F : Cube (Fin 9) → ℝ) :
    ∑ t : Point, F (pts t) = 512 * average F := by
  have hc : Fintype.card (Cube (Fin 9)) = 512 :=
    (Fintype.card_congr pts.symm).trans (by decide)
  calc
    _ = ∑ x : Cube (Fin 9), F x := pts.sum_comp F
    _ = _ := by rw [average, hc, ← mul_assoc] <;> norm_num

theorem coeff_sum (f : Cube (Fin 9) → ℝ) (s : Point) :
    ∑ t : Point, f (pts t) * (ch t s : ℝ) = 512 * fourierCoeff f s := by
  simp only [ch_cast]
  unfold fourierCoeff
  exact lift_sum (fun x => f x * character s x)

def poly (p : Row) (t : Point) : ℤ :=
  (∑ a ∈ heavy.powersetCard p.1.val, ch t a) *
    ∑ b ∈ light.powersetCard p.2.val, ch t b

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem mask_check : ∀ a ∈ heavy.powerset, ∀ b ∈ light.powerset,
    Disjoint a b ∧ cost (a ∪ b) = 4 * a.card + b.card := by
  decide

private theorem poly_zero (d : ℕ) (f : Cube (Fin 9) → ℝ)
    (hz : ∀ s : Point, d < cost s → fourierCoeff f s = 0)
    (p : Row) (hp : d < 4*p.1.val + p.2.val) :
    ∑ t : Point, f (pts t) * (poly p t : ℝ) = 0 := by
  have one (a b : Point) (ha : a ∈ heavy.powersetCard p.1.val)
      (hb : b ∈ light.powersetCard p.2.val) :
      ∑ t : Point, f (pts t) * ((ch t a : ℝ) * (ch t b : ℝ)) = 0 := by
    obtain ⟨ha₁, ha₂⟩ := Finset.mem_powersetCard.mp ha
    obtain ⟨hb₁, hb₂⟩ := Finset.mem_powersetCard.mp hb
    obtain ⟨hab, hc⟩ := mask_check a (Finset.mem_powerset.mpr ha₁)
      b (Finset.mem_powerset.mpr hb₁)
    have hcost : d < cost (a ∪ b) := by rwa [hc, ha₂, hb₂]
    have hun (t : Point) : ch t (a ∪ b) = ch t a * ch t b := Finset.prod_union hab
    have h := coeff_sum f (a ∪ b)
    rw [hz _ hcost, mul_zero] at h
    simpa only [hun, Int.cast_mul] using h
  calc
    _ = ∑ t : Point, ∑ a ∈ heavy.powersetCard p.1.val, ∑ b ∈ light.powersetCard p.2.val,
        f (pts t) * ((ch t a : ℝ) * (ch t b : ℝ)) := by
          apply Finset.sum_congr rfl
          intro t _
          simp only [poly, Int.cast_mul, Int.cast_sum]
          rw [Finset.sum_mul]
          simp only [Finset.mul_sum]
    _ = ∑ a ∈ heavy.powersetCard p.1.val, ∑ b ∈ light.powersetCard p.2.val,
        ∑ t : Point, f (pts t) * ((ch t a : ℝ) * (ch t b : ℝ)) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro a _
          rw [Finset.sum_comm]
    _ = 0 := Finset.sum_eq_zero (fun a ha =>
      Finset.sum_eq_zero (fun b hb => one a b ha hb))

def rows (d : ℕ) : Finset (Row × ℤ) :=
  if d = 0 then {((1,0),120), ((0,1),60)}
  else if d ≤ 2 then {((0,3),-60), ((0,5),-60), ((1,0),120)}
  else if d = 3 then {((0,5),60), ((1,0),120)}
  else if d ≤ 5 then {((1,2),-30), ((2,1),-60), ((3,0),-120),
                      ((3,2),-30), ((4,1),-60)}
  else if d ≤ 7 then {((1,4),20), ((2,1),-60), ((3,0),-120),
                      ((3,4),20), ((4,1),-60)}
  else if d ≤ 10 then {((2,3),10), ((2,5),-40), ((3,0),-45),
                       ((3,2),25), ((3,4),-25), ((4,1),40), ((4,5),-100)}
  else if d ≤ 13 then {((3,2),18), ((3,4),-8), ((4,1),55),
                       ((4,3),-5), ((4,5),-5)}
  else ∅

def residual (d : ℕ) (t : Point) : ℤ :=
  60 * score t - ∑ q ∈ rows d, q.2 * poly q.1 t

def bound (d : ℕ) : ℤ := ∑ t : Point, |residual d t|

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certificate : ∀ d : Fin 22,
    (∀ q ∈ rows d.val, d.val < 4*q.1.1.val + q.1.2.val) ∧
    bound d.val ^ 2 ≤ (30720 : ℤ)^2 * (d.val : ℤ) := by
  decide

theorem no_weighted_amplifier (d : Fin 22) (f : Cube (Fin 9) → ℝ)
    (hf : ∀ x, |f x| ≤ 1)
    (hz : ∀ s : Point, d.val < cost s → fourierCoeff f s = 0) :
    average (fun x => f x * form x) ≤ Real.sqrt (d.val : ℝ) := by
  have hz' : (∑ t : Point, ∑ q ∈ rows d.val,
      (q.2 : ℝ) * (f (pts t) * (poly q.1 t : ℝ))) = 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro q hq
    rw [← Finset.mul_sum, poly_zero d.val f hz q.1 ((certificate d).1 q hq), mul_zero]
  have heq : (∑ t : Point, f (pts t) * (residual d.val t : ℝ)) =
      60 * ∑ t : Point, f (pts t) * (score t : ℝ) := by
    calc
      _ = ∑ t : Point, ((60 : ℝ) * (f (pts t) * (score t : ℝ)) -
          ∑ q ∈ rows d.val, (q.2 : ℝ) * (f (pts t) * (poly q.1 t : ℝ))) := by
            apply Finset.sum_congr rfl
            intro t _
            simp [residual, mul_sub, Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc]
      _ = _ := by rw [Finset.sum_sub_distrib, hz', sub_zero, Finset.mul_sum]
  have hu : (∑ t : Point, f (pts t) * (residual d.val t : ℝ)) ≤ (bound d.val : ℝ) := by
    calc
      _ ≤ ∑ t : Point, |(residual d.val t : ℝ)| := by
        apply Finset.sum_le_sum
        intro t _
        exact (le_abs_self _).trans (by
          rw [abs_mul]
          simpa only [one_mul] using mul_le_mul_of_nonneg_right (hf (pts t))
            (abs_nonneg (residual d.val t : ℝ)))
      _ = _ := by simp [bound]
  have hsq : (bound d.val : ℝ)^2 ≤ (30720 : ℝ)^2 * (d.val : ℝ) := by
    exact_mod_cast (certificate d).2
  have hb : (bound d.val : ℝ) ≤ 30720 * Real.sqrt (d.val : ℝ) := by
    by_contra! h
    have hlt := mul_self_lt_mul_self
      (show 0 ≤ 30720 * Real.sqrt (d.val : ℝ) by positivity) h
    nlinarith only [hsq, hlt, Real.sq_sqrt (Nat.cast_nonneg d.val : (0:ℝ) ≤ d.val)]
  have hnum : ∑ t : Point, f (pts t) * (score t : ℝ) =
      512 * average (fun x => f x * form x) := by
    simp only [score_cast]
    exact lift_sum (fun x => f x * form x)
  linarith only [heq, hu, hb, hnum]

end NineBitRepair



end Problem
