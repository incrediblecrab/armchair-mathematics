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


private theorem descent_arith {n : ℕ} (hn : 14 ≤ n)
    (w : Fin n → ℤ) (t : Fin n → Fin n → ℝ) (k : ℤ)
    (hk : 17 < k) (hs : ∑ i, w i = 2*k)
    (hd : ∀ i, t i i = 0) (sym : ∀ i j, t i j = t j i)
    (hu : ∀ i j, i ≠ j → t i j ≤ -(2*(k : ℝ)-34))
    (hl : ∀ i j, i ≠ j → 2*(k : ℝ)-34-2*w i ≤ t i j)
    (hr : ∀ i, ∃ z : ℤ, 4*(w i : ℝ) + ∑ j, t i j = 8*z)
    (hg : k = 18 → ∃ z : ℤ, ∑ i, ∑ j, t i j = 48*z) : False := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have hw (i : Fin n) : 2*k-34 ≤ w i := by
    obtain ⟨j,hj⟩ := exists_ne i
    have h₁ := hl i j (Ne.symm hj)
    have h₂ := hu i j (Ne.symm hj)
    exact_mod_cast (show 2*(k:ℝ)-34 ≤ w i by linarith)
  have hnw := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hw i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hs] at hnw
  have hna : (14 : ℤ) ≤ n := by exact_mod_cast hn
  have h18 : k = 18 := by
    by_contra h
    have h19 : 19 ≤ k := by omega
    nlinarith [mul_nonneg (show (0:ℤ) ≤ (n:ℤ)-14 by omega)
      (show 0 ≤ 2*k-34 by omega)]
  subst k
  have hwr (i : Fin n) : 2 ≤ w i := by simpa using hw i
  have hn18 : (n : ℤ) ≤ 18 := by norm_num at hnw; omega
  obtain ⟨i,hi⟩ : ∃ i, w i = 2 := by
    by_contra! h
    have h3 (i : Fin n) : 3 ≤ w i := by have := hwr i; have := h i; omega
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h3 i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hs] at hh
    omega
  let U (i j : Fin n) : ℝ := (if j = i then 2 else 0) - 2
  have hU (i : Fin n) : ∑ j, U i j = 2 - 2*n := by
    simp [U, Finset.sum_sub_distrib, nsmul_eq_mul, mul_comm]
  have htop (i j : Fin n) : t i j ≤ U i j := by
    by_cases h : i = j
    · subst j; simp [U,hd]
    · have hh := hu i j h
      norm_num [U,Ne.symm h] at hh ⊢
      exact hh
  have htight (a b : Fin n) (ha : w a = 2) : t a b = U a b := by
    apply le_antisymm (htop a b)
    by_cases h : a = b
    · subst b; simp [U,hd]
    · have h' := hl a b h
      rw [ha] at h'
      norm_num [U,Ne.symm h] at h' ⊢
      linarith
  obtain ⟨v,hv⟩ := hr i
  simp_rw [htight i _ hi] at hv
  rw [hU, hi] at hv
  have hv' : (4*(2:ℤ) + (2-2*(n:ℤ))) = 8*v := by exact_mod_cast hv
  have hn17 : n = 17 := by omega
  let d (i : Fin n) : ℝ := w i - 2
  have d0 (i : Fin n) : 0 ≤ d i := by
    dsimp [d]; exact sub_nonneg.mpr (by exact_mod_cast hwr i)
  have hsum : ∑ i, d i = 2 := by
    have hs' : ∑ i, (w i : ℝ) = 2*18 := by exact_mod_cast hs
    norm_num [d, Finset.sum_sub_distrib, hs', hn17, nsmul_eq_mul]
  have hbot (a b : Fin n) : U a b - 2*d a*d b ≤ t a b := by
    by_cases he : a = b
    · subst b
      simp [U,hd] <;> nlinarith [sq_nonneg (d a)]
    by_cases hb : w b = 2
    · rw [sym a b, htight b a hb]
      simp [d,U,he,Ne.symm he,hb]
    have hb' : (3:ℤ) ≤ w b := by have := hwr b; omega
    have hdb : 1 ≤ d b := by
      have hb'' : (3:ℝ) ≤ w b := by exact_mod_cast hb'
      dsimp [d]; linarith
    have h' := hl a b he
    norm_num at h'
    have hp := mul_nonneg (d0 a) (sub_nonneg.mpr hdb)
    simp [U,Ne.symm he]
    dsimp [d] at hp ⊢
    nlinarith only [h',hp]
  have h₁ := Finset.sum_le_sum (s := Finset.univ) (fun a _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun b _ => hbot a b))
  have h₂ := Finset.sum_le_sum (s := Finset.univ) (fun a _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun b _ => htop a b))
  obtain ⟨z,hz⟩ := hg rfl
  simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, hU] at h₁
  simp_rw [hU] at h₂
  rw [hz] at h₁ h₂
  simp [hn17, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum, hsum] at h₁ h₂
  have z₁ : (-11:ℤ) ≤ z := by
    by_contra! h
    have h' : (z:ℝ) ≤ -12 := by exact_mod_cast (show z ≤ -12 by omega)
    linarith
  have z₂ : z ≤ -12 := by
    by_contra! h
    have h' : (-11:ℝ) ≤ z := by exact_mod_cast (show -11 ≤ z by omega)
    linarith
  omega

private theorem average_fold {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i j : ι) (hij : i ≠ j) (s : Bool) (f : Cube ι → ℝ) :
    average (fun x => f (Function.update x j (if s then !(x i) else x i))) =
      average (fun x => (1 + sign s * sign (x i) * sign (x j)) * f x) := by
  let flip (x : Cube ι) := Function.update x j (!(x j))
  have invol (x : Cube ι) : flip (flip x) = x := by
    funext a
    by_cases ha : a = j
    · subst a; simp [flip]
    · simp [flip, Function.update_of_ne ha]
  let e : Cube ι ≃ Cube ι := ⟨flip,flip,invol,invol⟩
  have hei (x : Cube ι) : e x i = x i := Function.update_of_ne hij _ _
  have hej (x : Cube ι) : e x j = !(x j) := Function.update_self _ _ _
  let G (x : Cube ι) := (1 + sign s * sign (x i) * sign (x j)) * f x
  have wt (u v w : Bool) : 1 + sign u * sign v * sign w =
      if (if u then !v else v) = w then 2 else 0 := by
    cases u <;> cases v <;> cases w <;> norm_num [sign]
  have hp (x : Cube ι) : G x + G (e x) =
      2 * f (Function.update x j (if s then !(x i) else x i)) := by
    dsimp only [G]
    rw [hei, hej, wt, wt]
    by_cases h : (if s then !(x i) else x i) = x j
    · have ht : (if s then !(x i) else x i) ≠ !(x j) := by
        rw [h]; cases x j <;> decide
      simp [h,ht]
    · have diff (a b : Bool) (h : a ≠ b) : a = !b := by
        cases a <;> cases b <;> simp_all
      have ht := diff _ _ h
      rw [if_neg h, if_pos ht, ht]
      change 0 * f x + 2 * f (e x) = 2 * f (e x)
      ring
  have H := Finset.sum_congr (s := Finset.univ) rfl (fun x _ => hp x)
  rw [Finset.sum_add_distrib, e.sum_comp G, ← Finset.mul_sum] at H
  unfold average
  apply congrArg ((Fintype.card (Cube ι) : ℝ)⁻¹ * ·)
  change _ = ∑ x, G x
  linarith only [H]



end Problem
