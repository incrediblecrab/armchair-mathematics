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


def cqPin {ι : Type*} [DecidableEq ι] (i : ι) (b : Bool)
    (f : Cube ι → ℝ) : Cube ι → ℝ :=
  fun x => f (Function.update x i b)

theorem cqSplit {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι)
    (f : Cube ι → ℝ) :
    average (cqPin i false f) + average (cqPin i true f) =
      average f + average f := by
  let g : Cube ι → Cube ι := fun x => Function.update x i (!(x i))
  have hg (x : Cube ι) : g (g x) = x := by
    funext j
    by_cases h : j = i
    · subst j; simp [g]
    · simp [g, Function.update_of_ne h]
  let e : Cube ι ≃ Cube ι := ⟨g, g, hg, hg⟩
  have he : (∑ x, f (g x)) = ∑ x, f x := e.sum_comp f
  have hp (x : Cube ι) : cqPin i false f x + cqPin i true f x =
      f x + f (g x) := by
    have hu : Function.update x i (x i) = x := by
      funext j
      by_cases h : j = i
      · subst j; simp
      · simp [Function.update_of_ne h]
    cases h : x i with
    | false =>
      have h0 : Function.update x i false = x := by simpa only [h] using hu
      simp [cqPin, g, h, h0]
    | true =>
      have h1 : Function.update x i true = x := by simpa only [h] using hu
      simp [cqPin, g, h, h1, add_comm]
  have hs : (∑ x, cqPin i false f x) + (∑ x, cqPin i true f x) =
      (∑ x, f x) + ∑ x, f x := calc
    _ = ∑ x, (cqPin i false f x + cqPin i true f x) := Finset.sum_add_distrib.symm
    _ = ∑ x, (f x + f (g x)) := Finset.sum_congr rfl (fun x _ => hp x)
    _ = _ := by rw [Finset.sum_add_distrib, he]
  simpa only [average, ← mul_add] using
    congrArg (fun v : ℝ => (Fintype.card (Cube ι) : ℝ)⁻¹ * v) hs

theorem cqAvgIrrel {α : Type*} (a b : Fintype α) (f : α → ℝ) :
    @average α a f = @average α b f := by
  rw [Subsingleton.elim a b]

theorem cqCoeff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Cube ι → ℝ) (i : ι) :
    fourierCoeff f {i} = average (fun x => f x * sign (x i)) := by
  classical
  simp only [fourierCoeff, character, Finset.prod_singleton] <;> apply cqAvgIrrel

theorem cqCurrent {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι)
    (f : Cube ι → ℝ) :
    2 * fourierCoeff f {i} =
      average (cqPin i false f) - average (cqPin i true f) := by
  have h := cqSplit i (fun x => f x * sign (x i))
  have h0 : cqPin i false (fun x => f x * sign (x i)) = cqPin i false f := by
    funext x; simp [cqPin, sign]
  have h1 : cqPin i true (fun x => f x * sign (x i)) =
      fun x => -(cqPin i true f x) := by
    funext x; simp [cqPin, sign]
  have hn (u : Cube ι → ℝ) : average (fun x => -u x) = -average u := by
    simp [average, Finset.sum_neg_distrib]
  rw [h0, h1, hn] at h
  rw [cqCoeff]
  linarith

theorem cqOther {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι)
    (hji : j ≠ i) (f : Cube ι → ℝ) :
    fourierCoeff (cqPin i false f) {j} + fourierCoeff (cqPin i true f) {j} =
      fourierCoeff f {j} + fourierCoeff f {j} := by
  have hp (b : Bool) : cqPin i b (fun x => f x * sign (x j)) =
      fun x => cqPin i b f x * sign (x j) := by
    funext x
    simp [cqPin, Function.update_of_ne hji]
  simpa only [cqCoeff, hp] using cqSplit i (fun x => f x * sign (x j))

theorem cqHere {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι)
    (b : Bool) (f : Cube ι → ℝ) : fourierCoeff (cqPin i b f) {i} = 0 := by
  have hp (v : Bool) : cqPin i v (cqPin i b f) = cqPin i b f := by
    funext x
    apply congrArg f
    funext j
    by_cases h : j = i
    · subst j; simp
    · simp [Function.update_of_ne h]
  have h := cqCurrent i (cqPin i b f)
  rw [hp, hp] at h
  linarith

theorem cqSum {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι)
    (f : Cube ι → ℝ) :
    singletonSum (cqPin i false f) + singletonSum (cqPin i true f) +
      2 * fourierCoeff f {i} = 2 * singletonSum f := by
  have hp (j : ι) :
      fourierCoeff (cqPin i false f) {j} + fourierCoeff (cqPin i true f) {j} +
        (if i = j then 2 * fourierCoeff f {i} else 0) = 2 * fourierCoeff f {j} := by
    by_cases h : j = i
    · subst j; simp [cqHere]
    · simpa [Ne.symm h, two_mul] using cqOther i j h f
  have hs := Finset.sum_congr (s₁ := (Finset.univ : Finset ι)) rfl (fun j _ => hp j)
  have hi : (∑ j : ι, if i = j then 2 * fourierCoeff f {i} else 0) =
      2 * fourierCoeff f {i} := calc
    _ = (if i = i then 2 * fourierCoeff f {i} else 0) := by
      apply Finset.sum_eq_single i
      · intro j _ hj; simp [Ne.symm hj]
      · intro h; exact (h (Finset.mem_univ i)).elim
    _ = _ := if_pos rfl
  simpa only [singletonSum, Finset.sum_add_distrib, hi, Finset.mul_sum] using hs

theorem cqMeanSq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : Cube ι → ℝ} (hb : IsBoolean f) : (average f)^2 ≤ 1 := by
  have hp (x : Cube ι) : -1 ≤ f x ∧ f x ≤ 1 := by
    rcases hb x with h | h <;> rw [h] <;> norm_num
  have hn : 0 < (Fintype.card (Cube ι) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hu : average f ≤ 1 := by
    rw [average, ← div_eq_inv_mul, div_le_iff₀ hn]
    simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Cube ι))) (fun x _ => (hp x).2)
  have hl : -1 ≤ average f := by
    rw [average, ← div_eq_inv_mul, le_div_iff₀ hn]
    simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Cube ι))) (fun x _ => (hp x).1)
  nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ average f + 1 by linarith)]

noncomputable def cqFee (v : ℝ) : ℝ := if v = 0 then 0 else 1

inductive CQStrategy {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (Cube ι → ℝ) → ℝ → Prop where
  | stop (f : Cube ι → ℝ) (h : ∀ i, fourierCoeff f {i} = 0) : CQStrategy f 0
  | ask (f : Cube ι → ℝ) (i : ι) {a b : ℝ}
      (l : CQStrategy (cqPin i false f) a) (r : CQStrategy (cqPin i true f) b) :
      CQStrategy f (cqFee (fourierCoeff f {i}) + (a + b) / 2)

theorem cqNonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : Cube ι → ℝ} {c : ℝ} (t : CQStrategy f c) : 0 ≤ c := by
  induction t with
  | stop => exact le_rfl
  | @ask f i a b l r hl hr =>
    have hh : 0 ≤ cqFee (fourierCoeff f {i}) := by unfold cqFee; split <;> norm_num
    linarith

theorem cqDual {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : Cube ι → ℝ} {c : ℝ} (z : ℝ) (t : CQStrategy f c) :
    IsBoolean f → 2*z*singletonSum f ≤ c*z^2 + (1-(average f)^2) := by
  induction t with
  | stop f h =>
    intro hb
    have hs : singletonSum f = 0 := by simp [singletonSum, h]
    rw [hs]
    nlinarith only [cqMeanSq hb]
  | @ask f i a b l r hl hr =>
    intro hb
    have hx := hl (fun x => hb (Function.update x i false))
    have hy := hr (fun x => hb (Function.update x i true))
    have hm := cqSplit i f
    have hd := cqCurrent i f
    have hv : (average (cqPin i false f))^2 + (average (cqPin i true f))^2 =
        2*(average f)^2 + 2*(fourierCoeff f {i})^2 := by
      rw [show average (cqPin i false f) = average f + fourierCoeff f {i} by linarith,
          show average (cqPin i true f) = average f - fourierCoeff f {i} by linarith]
      ring
    have hs := congrArg (fun y : ℝ => z*y) (cqSum i f)
    have hq : 2*z*fourierCoeff f {i} ≤
        cqFee (fourierCoeff f {i})*z^2 + (fourierCoeff f {i})^2 := by
      by_cases h : fourierCoeff f {i} = 0
      · simp [cqFee, h]
      · simp only [cqFee, if_neg h, one_mul]
        nlinarith [sq_nonneg (z - fourierCoeff f {i})]
    linarith (config := { linearize := false }) only [hx, hy, hs, hv, hq]

theorem cqBound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : Cube ι → ℝ} {c : ℝ} (t : CQStrategy f c) (hb : IsBoolean f) :
    singletonSum f ^ 2 ≤ c * (1 - (average f)^2) := by
  by_cases hz : c = 0
  · have hs : singletonSum f = 0 := by
      by_contra hn
      have hh := cqDual (singletonSum f)⁻¹ t hb
      rw [hz, zero_mul, zero_add, mul_assoc, inv_mul_cancel₀ hn, mul_one] at hh
      nlinarith only [hh, sq_nonneg (average f)]
    simp [hs, hz]
  · let z := singletonSum f / c
    have hs : c*z = singletonSum f := by dsimp [z]; field_simp [hz]
    have hd := cqDual z t hb
    calc
      singletonSum f ^ 2 = c*(2*z*singletonSum f - c*z^2) := by rw [← hs]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hd]) (cqNonneg t)

theorem cqSuffices (K : ℝ) (hK : 0 ≤ K)
    (h : ∀ n : ℕ, ∀ f : Cube (Fin n) → ℝ, IsBoolean f →
      ∃ c : ℝ, CQStrategy f c ∧ c ≤ K * (fourierDegree f : ℝ)) : P := by
  refine ⟨Real.sqrt K, ?_⟩
  intro n f hb
  obtain ⟨c, t, hc⟩ := h n f hb
  have h2 : singletonSum f ^ 2 ≤ K * (fourierDegree f : ℝ) := calc
    _ ≤ c * (1 - (average f)^2) := cqBound t hb
    _ ≤ c * 1 := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (average f)]) (cqNonneg t)
    _ ≤ _ := by simpa using hc
  calc
    singletonSum f ≤ |singletonSum f| := le_abs_self _
    _ = Real.sqrt (singletonSum f ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (K * (fourierDegree f : ℝ)) := Real.sqrt_le_sqrt h2
    _ = _ := Real.sqrt_mul hK _



end Problem
