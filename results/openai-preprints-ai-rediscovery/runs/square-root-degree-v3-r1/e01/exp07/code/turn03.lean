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
    · subst j
      simp [g]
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

theorem cqCoeff {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) (i : ι) :
    fourierCoeff f {i} = average (fun x => f x * sign (x i)) := by
  classical
  simp [fourierCoeff, character]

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



end Problem
