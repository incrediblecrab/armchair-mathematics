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

-- library carried over from square-root-degree-v3-r2

-- from e03/library/l00
private def foldPoint {ι : Type*} [DecidableEq ι] (i j : ι) (b : Bool)
    (x : Cube ι) : Cube ι := Function.update x j (if b then !(x i) else x i)

private def flipEquiv {ι : Type*} [DecidableEq ι] (j : ι) : Cube ι ≃ Cube ι := by
  let g (x : Cube ι) := Function.update x j (!(x j))
  have hg (x : Cube ι) : g (g x) = x := by
    funext a
    by_cases h : a = j
    · subst a; simp [g]
    · simp [g, Function.update_of_ne h]
  exact ⟨g,g,hg,hg⟩

private theorem coeffAvg {ι : Type*} [Fintype ι] (J : Fintype (Cube ι))
    (f : Cube ι → ℝ) (S : Finset ι) :
    fourierCoeff f S = @average _ J (fun x => f x * character S x) := by
  have aux (I K : Fintype (Cube ι)) (g : Cube ι → ℝ) :
      @average _ I g = @average _ K g := by rw [Subsingleton.elim I K]
  unfold fourierCoeff
  exact aux _ _ _

private theorem average_fold {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i j : ι) (hij : i ≠ j) (s : Bool) (f : Cube ι → ℝ) :
    average (fun x => f (foldPoint i j s x)) =
      average (fun x => (1 + sign s * sign (x i) * sign (x j)) * f x) := by
  let e := flipEquiv j
  have hei (x : Cube ι) : e x i = x i := Function.update_of_ne hij _ _
  have hej (x : Cube ι) : e x j = !(x j) := Function.update_self _ _ _
  let G (x : Cube ι) := (1 + sign s * sign (x i) * sign (x j)) * f x
  have wt (u v w : Bool) : 1 + sign u * sign v * sign w =
      if (if u then !v else v) = w then 2 else 0 := by
    cases u <;> cases v <;> cases w <;> norm_num [sign]
  have hp (x : Cube ι) : G x + G (e x) = 2 * f (foldPoint i j s x) := by
    dsimp only [G]
    rw [hei, hej, wt, wt]
    by_cases h : (if s then !(x i) else x i) = x j
    · simp [foldPoint,h]
    · have diff (a b : Bool) (h : a ≠ b) : a = !b := by
        cases a <;> cases b <;> simp_all
      have ht := diff _ _ h
      rw [if_neg h, if_pos ht]
      unfold foldPoint
      rw [ht]
      change 0 * f x + 2 * f (e x) = 2 * f (e x)
      ring
  have H := Finset.sum_congr (s₁ := Finset.univ) rfl (fun x _ => hp x)
  rw [Finset.sum_add_distrib, e.sum_comp G, ← Finset.mul_sum] at H
  unfold average
  apply congrArg ((Fintype.card (Cube ι) : ℝ)⁻¹ * ·)
  change _ = ∑ x, G x
  linarith only [H]

private theorem ch_update {ι : Type*} [DecidableEq ι] {j : ι} {S : Finset ι}
    (hj : j ∉ S) (x : Cube ι) (b : Bool) :
    character S (Function.update x j b) = character S x := by
  unfold character
  apply Finset.prod_congr rfl
  intro a ha
  rw [Function.update_of_ne (show a ≠ j by rintro rfl; exact hj ha)]

private theorem ch_ins {ι : Type*} [DecidableEq ι] {j : ι} {S : Finset ι}
    (hj : j ∉ S) (x : Cube ι) :
    character (insert j S) x = sign (x j) * character S x := by
  simp [character,hj]

private theorem ch_split {ι : Type*} [DecidableEq ι] {j : ι} {S : Finset ι}
    (hj : j ∈ S) (x : Cube ι) :
    character S x = sign (x j) * character (S.erase j) x := by
  simpa only [Finset.insert_erase hj] using ch_ins (Finset.notMem_erase j S) x

private theorem ch_toggle {ι : Type*} [DecidableEq ι] {i j : ι} (hij : i ≠ j)
    {S : Finset ι} (hj : j ∉ S) (x : Cube ι) :
    sign (x i) * sign (x j) * character S x =
      character (insert j (if i ∈ S then S.erase i else insert i S)) x := by
  by_cases hi : i ∈ S
  · have hn : j ∉ S.erase i := fun h => hj (Finset.mem_of_mem_erase h)
    rw [if_pos hi, ch_ins hn x, ch_split hi x]
    cases hx : x i <;> cases hy : x j <;> simp [sign]
  · have hn : j ∉ insert i S := by simp [Ne.symm hij,hj]
    rw [if_neg hi, ch_ins hn x, ch_ins hi x]
    ring

private theorem fold_coeff_away {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Cube ι → ℝ) {i j : ι} (hij : i ≠ j) (b : Bool)
    {S : Finset ι} (hj : j ∉ S) :
    fourierCoeff (fun x => f (foldPoint i j b x)) S =
      fourierCoeff f S + sign b *
        fourierCoeff f (insert j (if i ∈ S then S.erase i else insert i S)) := by
  have hp (x : Cube ι) : character S (foldPoint i j b x) = character S x :=
    ch_update hj x _
  calc
    _ = average (fun x => f (foldPoint i j b x) * character S (foldPoint i j b x)) := by
      simp only [coeffAvg (inferInstance : Fintype (Cube ι)), hp]
    _ = average (fun x => (1 + sign b * sign (x i) * sign (x j)) *
        (f x * character S x)) := average_fold i j hij b (fun x => f x * character S x)
    _ = _ := by
      have hx (x : Cube ι) : (1 + sign b * sign (x i) * sign (x j)) *
          (f x * character S x) = f x * character S x + sign b *
          (f x * character (insert j (if i ∈ S then S.erase i else insert i S)) x) := by
        rw [← ch_toggle hij hj x]
        ring
      simp only [coeffAvg (inferInstance : Fintype (Cube ι)),average]
      simp_rw [hx, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring

private theorem fold_coeff_hit {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Cube ι → ℝ) {i j : ι} (hij : i ≠ j) (b : Bool)
    {S : Finset ι} (hj : j ∈ S) :
    fourierCoeff (fun x => f (foldPoint i j b x)) S = 0 := by
  let e := flipEquiv j
  have hei (x : Cube ι) : e x i = x i := Function.update_of_ne hij _ _
  have hej (x : Cube ι) : e x j = !(x j) := Function.update_self _ _ _
  have hp (x : Cube ι) : foldPoint i j b (e x) = foldPoint i j b x := by
    unfold foldPoint
    rw [hei]
    funext a
    by_cases h : a = j
    · subst a; simp
    · simp only [Function.update_of_ne h]
      exact Function.update_of_ne h _ _
  let G (x : Cube ι) := f (foldPoint i j b x) * character S x
  have hG (x : Cube ι) : G (e x) = -G x := by
    dsimp only [G]
    rw [hp, ch_split hj (e x), ch_split hj x, hej]
    have ha : character (S.erase j) (e x) = character (S.erase j) x :=
      ch_update (Finset.notMem_erase _ _) x _
    rw [ha]
    cases h : x j <;> simp [sign]
  have hh := e.sum_comp G
  simp_rw [hG, Finset.sum_neg_distrib] at hh
  have hz : ∑ x, G x = 0 := by linarith only [hh]
  rw [coeffAvg (inferInstance : Fintype (Cube ι))]
  change (Fintype.card (Cube ι) : ℝ)⁻¹ * (∑ x, G x) = 0
  rw [hz,mul_zero]

private theorem fold_degree {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Cube ι → ℝ) {i j : ι} (hij : i ≠ j) (b : Bool) :
    fourierDegree (fun x => f (foldPoint i j b x)) ≤ fourierDegree f := by
  classical
  have hd {S : Finset ι} (h : fourierCoeff f S ≠ 0) : S.card ≤ fourierDegree f :=
    Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  apply Finset.sup_le
  intro S hm
  have hn := (Finset.mem_filter.mp hm).2
  by_cases hj : j ∈ S
  · exact False.elim (hn (fold_coeff_hit f hij b hj))
  rw [fold_coeff_away f hij b hj] at hn
  by_cases h : fourierCoeff f S = 0
  · rw [h,zero_add] at hn
    have hd' := hd (right_ne_zero_of_mul hn)
    apply le_trans _ hd'
    by_cases hi : i ∈ S
    · have hj' : j ∉ S.erase i := fun h' => hj (Finset.mem_of_mem_erase h')
      rw [if_pos hi, Finset.card_insert_of_notMem hj', Finset.card_erase_add_one hi]
    · rw [if_neg hi]
      exact Finset.card_le_card ((Finset.subset_insert i S).trans (Finset.subset_insert j _))
  · exact hd h

private theorem fold_singletonSum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Cube ι → ℝ) {i j : ι} (hij : i ≠ j) (b : Bool) :
    singletonSum (fun x => f (foldPoint i j b x)) =
      singletonSum f + (sign b - 1) * fourierCoeff f {j} + sign b *
        ∑ a ∈ (Finset.univ.erase j).erase i, fourierCoeff f (insert j (insert i {a})) := by
  let V := (Finset.univ.erase j).erase i
  let F (a : ι) := fourierCoeff (fun x => f (foldPoint i j b x)) {a}
  let c (a : ι) := fourierCoeff f {a}
  let q (a : ι) := fourierCoeff f (insert j (insert i {a}))
  have spl (g : ι → ℝ) : ∑ a, g a = (∑ a ∈ V, g a) + g i + g j := by
    have hi : i ∈ (Finset.univ : Finset ι).erase j := Finset.mem_erase.mpr ⟨hij,Finset.mem_univ _⟩
    dsimp only [V]
    rw [Finset.sum_erase_add _ _ hi, Finset.sum_erase_add _ _ (Finset.mem_univ j)]
  have hj0 : F j = 0 := fold_coeff_hit f hij b (Finset.mem_singleton_self j)
  have hi' : F i = c i + sign b * c j := by
    have H := fold_coeff_away f hij b (S := {i}) (by simp [Ne.symm hij])
    simpa [F,c] using H
  have hfar : ∑ a ∈ V, F a = (∑ a ∈ V, c a) + sign b * ∑ a ∈ V, q a := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a ha
    have hai : a ≠ i := (Finset.mem_erase.mp ha).1
    have haj : a ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
    have H := fold_coeff_away f hij b (S := {a}) (by simp [Ne.symm haj])
    simpa [F,c,q,Ne.symm hai] using H
  change (∑ a, F a) = (∑ a, c a) + (sign b - 1) * c j + sign b * ∑ a ∈ V, q a
  rw [spl F,spl c,hj0,hi',hfar]
  ring

private theorem fold_odd {ι : Type*} [DecidableEq ι] (f : Cube ι → ℝ)
    (hf : ∀ x : Cube ι, f (fun a => !(x a)) = -f x) (i j : ι) (b : Bool)
    (x : Cube ι) :
    f (foldPoint i j b (fun a => !(x a))) = -f (foldPoint i j b x) := by
  rw [← hf (foldPoint i j b x)]
  congr 1
  funext a
  by_cases h : a = j
  · subst a; cases b <;> simp [foldPoint]
  · simp [foldPoint, Function.update_of_ne h]

-- from e03/library/l01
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

-- from e03/library/l02
private def cutToggle {ι : Type*} [DecidableEq ι] (i : ι) : Cube ι ≃ Cube ι where
  toFun x j := if i = j then !(x j) else x j
  invFun x j := if i = j then !(x j) else x j
  left_inv x := by funext j; by_cases h : i = j <;> simp [h]
  right_inv x := by funext j; by_cases h : i = j <;> simp [h]

private theorem cut_toggle_sign {ι : Type*} [DecidableEq ι] (i j : ι) (x : Cube ι) :
    sign (cutToggle i x j) = (if i = j then (-1 : ℝ) else 1) * sign (x j) := by
  by_cases h : i = j
  · subst j
    cases e : x i <;> simp [cutToggle, e, sign]
  · simp [cutToggle, h]

private theorem cut_toggle_char {ι : Type*} [DecidableEq ι] (i : ι) (s : Finset ι)
    (x : Cube ι) :
    character s (cutToggle i x) = (if i ∈ s then (-1 : ℝ) else 1) * character s x := by
  unfold character
  simp only [cut_toggle_sign, Finset.prod_mul_distrib]
  suffices h : (∏ j ∈ s, (if i = j then (-1 : ℝ) else 1)) =
      (if i ∈ s then -1 else 1) by rw [h]
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    by_cases hij : i = j
    · subst j; simp [hj, ih]
    · simp [hij, hj, ih]

private theorem cut_char_self {ι : Type*} (s : Finset ι) (x : Cube ι) :
    character s x * character s x = 1 := by
  unfold character
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ => by cases e : x i <;> norm_num [sign]

private theorem cut_orth {ι : Type*} [Fintype ι] [DecidableEq ι] (s t : Finset ι) :
    average (fun x => character s x * character t x) = if s = t then 1 else 0 := by
  by_cases hst : s = t
  · subst t
    have hc : (Fintype.card (Cube ι) : ℝ) ≠ 0 := by positivity
    simp only [if_pos rfl, average, cut_char_self, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ hc
  · rw [if_neg hst]
    have hex : ∃ i, ¬ (i ∈ s ↔ i ∈ t) := by
      classical
      by_contra h
      apply hst
      apply Finset.ext
      intro i
      by_contra hi
      exact h ⟨i, hi⟩
    obtain ⟨i, hi⟩ := hex
    let F (x : Cube ι) := character s x * character t x
    have hn (x : Cube ι) : F (cutToggle i x) = -F x := by
      simp only [F, cut_toggle_char]
      by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp_all
    have e : -(∑ x, F x) = ∑ x, F x := by
      simpa only [hn, Finset.sum_neg_distrib] using (cutToggle i).sum_comp F
    have hz : ∑ x, F x = 0 := by linarith only [e]
    change _ * (∑ x, F x) = 0
    rw [hz, mul_zero]

private theorem cut_avg_sum {α β : Type*} [Fintype α] (U : Finset β) (g : β → α → ℝ) :
    average (fun x => ∑ s ∈ U, g s x) = ∑ s ∈ U, average (g s) := by
  unfold average
  rw [Finset.sum_comm, Finset.mul_sum]

private theorem cut_avg_scale {α : Type*} [Fintype α] (a : ℝ) (g : α → ℝ) :
    average (fun x => a * g x) = a * average g := by
  unfold average
  rw [← Finset.mul_sum]
  ring

private theorem cut_avg_combo {α : Type*} [Fintype α] [Nonempty α] (g h : α → ℝ) :
    average (fun x => 1 - 2*g x + h x) = 1 - 2*average g + average h := by
  have hc : (Fintype.card α : ℝ) ≠ 0 := by positivity
  unfold average
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  field_simp [hc] <;> ring

private theorem cut_bessel {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) (hf : IsBoolean f)
    (U : Finset (Finset ι)) : ∑ s ∈ U, (fourierCoeff f s)^2 ≤ 1 := by
  classical
  let g (x : Cube ι) := ∑ t ∈ U, fourierCoeff f t * character t x
  have expand (h : Cube ι → ℝ) :
      average (fun x => g x * h x) =
        ∑ t ∈ U, fourierCoeff f t * average (fun x => h x * character t x) := by
    calc
      _ = average (fun x => ∑ t ∈ U, fourierCoeff f t * (h x * character t x)) := by
        apply congrArg average
        funext x
        dsimp only [g]
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun t _ => by ring
      _ = _ := by
        rw [cut_avg_sum U (fun t x => fourierCoeff f t * (h x * character t x))]
        exact Finset.sum_congr rfl fun t _ => cut_avg_scale _ _
  have proj (s : Finset ι) (hs : s ∈ U) :
      average (fun x => g x * character s x) = fourierCoeff f s := by
    rw [expand (character s)]
    simp [cut_orth, mul_ite, hs]
  have hgf : average (fun x => g x * f x) = ∑ s ∈ U, (fourierCoeff f s)^2 := by
    simpa only [fourierCoeff, pow_two] using expand f
  have hgg : average (fun x => g x * g x) = ∑ s ∈ U, (fourierCoeff f s)^2 := by
    rw [expand g]
    exact Finset.sum_congr rfl fun s hs => by rw [proj s hs, pow_two]
  have hnon : 0 ≤ average (fun x => (f x - g x)^2) := by unfold average; positivity
  have he (x : Cube ι) : (f x - g x)^2 = 1 - 2*(g x*f x) + g x*g x := by
    rcases hf x with hx | hx <;> rw [hx] <;> ring
  simp_rw [he] at hnon
  rw [cut_avg_combo (fun x => g x*f x) (fun x => g x*g x), hgf, hgg] at hnon
  linarith

-- from e03/library/l03
private noncomputable def cutL (m s : ℝ) : ℝ :=
  m + 1 + m*(m+1)*s / (2*(m-1)^2) +
    m*(m+1)*(s-(m-1))^2 / (6*(m-1)*(m-2)^2)

private theorem cutL_large (m s : ℝ) (hm : 12 ≤ m) (hs : 1 ≤ s) :
    m^2 / (m-3) ≤ cutL m s := by
  let a := m - 12
  let b := s - 1
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have hb : 0 ≤ b := by dsimp [b]; linarith
  have e₁ : m = 12 + a := by dsimp [a]; ring
  have e₂ : s = 1 + b := by dsimp [b]; ring
  have p₁ : 0 < m-1 := by linarith
  have p₂ : 0 < m-2 := by linarith
  have p₃ : 0 < m-3 := by linarith
  let D := 6*(m-1)^2*(m-2)^2*(m-3)
  have pD : 0 < D := by dsimp [D]; positivity
  have E : (cutL m s - m^2/(m-3))*D =
      (m-3)*(6*(m+1)*(m-1)^2*(m-2)^2 + 3*m*(m+1)*s*(m-2)^2 +
        m*(m+1)*(s-(m-1))^2*(m-1)) - 6*m^2*(m-1)^2*(m-2)^2 := by
    dsimp [cutL, D]
    field_simp [ne_of_gt p₁, ne_of_gt p₂, ne_of_gt p₃] <;> ring
  apply sub_nonneg.mp
  apply (mul_le_mul_iff_of_pos_right pD).mp
  rw [zero_mul, E, e₁, e₂]
  ring_nf <;> positivity

private theorem cut_top_pair (d tk tl pk pl qk ql : ℝ)
    (ht : tl < tk) (hl : 0 ≤ tl) (hp : pl ≠ 0)
    (ek : (d-1)*(d-2)*qk = pk*(tk^2-3*d+2))
    (el : (d-1)*(d-2)*ql = pl*(tl^2-3*d+2)) :
    pk ≠ pl ∨ qk ≠ ql := by
  by_cases e : pk = pl
  · right
    intro f
    rw [e, f] at ek
    have h : pl * (tk^2-tl^2) = 0 := by linear_combination el - ek
    have h' := (mul_eq_zero.mp h).resolve_left hp
    have pos := mul_pos (sub_pos.mpr ht) (show 0 < tk+tl by linarith)
    nlinarith only [h', pos]
  · exact Or.inl e

private theorem cut_pair_cert (m J b₀ b₁ a₀ a₁ : ℝ)
    (h₀ : (m*b₀)^2 ≤ J*(1-a₀^2)) (h₁ : (m*b₁)^2 ≤ J*(1-a₁^2)) :
    (m*((b₀+b₁)/2))^2 ≤ J*(1-((a₀+a₁)/2)^2-((a₀-a₁)/2)^2) := by
  nlinarith only [h₀, h₁, sq_nonneg (m*(b₀-b₁))]

private theorem cut_cert_sound (J A z w v u t : ℝ) (pJ : 0 < J)
    (hc : A^2 ≤ J*(1-z^2-w^2)) (hv : J*v^2+u^2+t^2 ≤ 1) :
    A*v+z*u+w*t ≤ 1 := by
  have h₁ : A^2+J*(z^2+w^2) ≤ J := by linarith only [hc]
  have h₂ : 0 ≤ J*v^2+u^2+t^2 := by positivity
  have h₃ := mul_le_mul h₁ hv h₂ pJ.le
  have h₄ : J*(A*v+z*u+w*t)^2 ≤ J*1 := by
    nlinarith only [h₃, sq_nonneg (A*u-J*z*v), sq_nonneg (A*t-J*w*v),
      mul_nonneg pJ.le (sq_nonneg (z*t-w*u))]
  have h₅ := (mul_le_mul_iff_of_pos_left pJ).mp h₄
  nlinarith only [h₅, sq_nonneg (A*v+z*u+w*t-1)]

private def penultNum (m j : ℕ) : ℤ :=
  if j = 0 then 0 else
    (-1 : ℤ)^(m-j) * ((m+1-2*j : ℕ) : ℤ) * ((m-1).choose (j-1) : ℤ)

private def cutMeanNum (m j : ℕ) : ℤ :=
  (2 : ℤ)^m - 2 * ∑ t ∈ Finset.range j, (m.choose t : ℤ)

private def cutBitNum (m j : ℕ) : ℤ :=
  if j = 0 then 0 else 2 * ((m-1).choose (j-1) : ℤ)

private theorem cut_small_cert :
    ∀ (i : Fin 5) (k l : Fin 6), k < l → l.val ≤ i.val+1 →
      let m := 2*(i.val+1)
      let J := if penultNum m k.val = penultNum m l.val then m-3 else m-1
      let a := cutMeanNum m k.val
      let c := cutMeanNum m l.val
      0 < J ∧ ((m : ℤ)*(cutBitNum m k.val + cutBitNum m l.val))^2 ≤
        (J : ℤ)*((2^(m+1) : ℤ)^2-(a+c)^2-(a-c)^2) := by
  decide

-- from e03/library/l04
namespace TileResynthesis

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

abbrev Tile := Bool × Bool × Bool × Bool

def sgn (b : Bool) : ℤ := if b then -1 else 1

def count (t : Tile) : ℕ :=
  t.1.toNat + t.2.1.toNat + t.2.2.1.toNat + t.2.2.2.toNat

def A (t : Tile) : ℤ :=
  sgn t.1 + sgn t.2.1 - sgn t.2.2.1 - sgn t.2.2.2

def B (t : Tile) : ℤ :=
  sgn t.1 - sgn t.2.1 + sgn t.2.2.1 - sgn t.2.2.2

def anti (t : Tile) : Tile := (!t.2.2.2, !t.2.2.1, !t.2.1, !t.1)

def allowance (k : ℕ) : ℤ := if k = 0 ∨ k = 4 then 0 else 4

theorem tileFacts : ∀ t : Tile,
    |A t| + |B t| ≤ allowance (count t) ∧
    ((count t = 0 ∨ count t = 4) → A t = 0 ∧ B t = 0) ∧
    (count t = 1 → A t ≠ 0 ∧ B t ≠ 0) := by decide

theorem antiFacts : ∀ t : Tile, A (anti t) = A t ∧ B (anti t) = B t := by decide

def origBit (a b : Bool) (y : Fin 256) : Bool :=
  let v := y.val.testBit
  let hit :=
    ((b != a && v 0 != a && v 1 != a) && (v 2 != v 3 || v 2 != v 4)) ||
    ((v 2 != a && v 3 != a && v 4 != a) && (v 5 != v 6 || v 5 != v 7)) ||
    ((v 5 != a && v 6 != a && v 7 != a) && (b != v 0 || b != v 1))
  if hit then !a else a

def orig (y : Fin 256) : Tile :=
  (origBit false false y, origBit false true y,
   origBit true false y, origBit true true y)

theorem splitCounts :
    (Finset.univ.filter (fun y : Fin 256 => count (orig y) = 0 ∨ count (orig y) = 4)).card = 92 ∧
    (Finset.univ.filter (fun y : Fin 256 => count (orig y) = 1 ∨ count (orig y) = 3)).card = 80 ∧
    (Finset.univ.filter (fun y : Fin 256 => count (orig y) = 2)).card = 84 := by decide

theorem allowanceSum : (∑ y : Fin 256, allowance (count (orig y))) = 656 := by decide

theorem peripheralNumerators : ∀ i : Fin 8,
    (∑ y : Fin 256, (4 - 2 * (count (orig y) : ℤ)) * sgn (y.val.testBit i.val)) = 192 := by
  decide

def masks : Finset ℕ :=
  {15, 29, 45, 77, 141, 63, 95, 159, 111, 175, 207, 125, 189, 221, 237, 255}

def size (s : ℕ) : ℕ := ∑ i ∈ Finset.range 8, (s.testBit i).toNat

def chi (s : ℕ) (y : Fin 256) : ℤ :=
  ∏ i ∈ Finset.range 8, sgn (s.testBit i && y.val.testBit i)

def dual (y : Fin 256) : ℤ := ∑ s ∈ masks, chi s y

theorem masksLarge : ∀ s ∈ masks, 4 ≤ size s := by decide

theorem dualCertificate :
    dual 0 = 16 ∧ dual 255 = 16 ∧ count (orig 0) = 1 ∧
    ∀ y : Fin 256, y = 0 ∨ y = 255 ∨
      count (orig y) = 0 ∨ count (orig y) = 4 ∨ dual y = 0 := by decide

def numer (c : Tile → ℤ) (t : Fin 256 → Tile) (s : ℕ) : ℤ :=
  ∑ y, c (t y) * chi s y

theorem forced (t : Fin 256 → Tile) (hm : ∀ y, count (t y) = count (orig y))
    (c : Tile → ℤ) (hc : ∀ u, count u = 0 ∨ count u = 4 → c u = 0)
    (h1 : ∀ u, count u = 1 → c u ≠ 0) (hend : c (t 255) = c (t 0)) :
    ∃ s ∈ masks, numer c t s ≠ 0 := by
  obtain ⟨h0, hf, hc0, hcert⟩ := dualCertificate
  have hn := h1 (t 0) ((hm 0).trans hc0)
  have hne : (0 : Fin 256) ≠ 255 := by decide
  have hform (y : Fin 256) : c (t y) * dual y =
      (if y = 0 then c (t 0) * 16 else 0) +
      (if y = 255 then c (t 0) * 16 else 0) := by
    by_cases hz : y = 0
    · subst y
      simp [h0, hne]
    by_cases he : y = 255
    · subst y
      simp [hf, Ne.symm hne, hend]
    rw [ite_eq_right hz, ite_eq_right he, zero_add]
    rcases hcert y with h | h | h | h | h
    · exact (hz h).elim
    · exact (he h).elim
    · simp [hc _ (Or.inl ((hm y).trans h))]
    · simp [hc _ (Or.inr ((hm y).trans h))]
    · simp [h]
  have hsum : (∑ y, c (t y) * dual y) = c (t 0) * 16 + c (t 0) * 16 := by
    simp_rw [hform]
    simp [Finset.sum_add_distrib]
  by_contra! hz
  have hzero : (∑ y, c (t y) * dual y) = 0 := calc
    _ = ∑ y : Fin 256, ∑ s ∈ masks, c (t y) * chi s y := by
      simp only [dual, Finset.mul_sum]
    _ = ∑ s ∈ masks, numer c t s := Finset.sum_comm
    _ = 0 := Finset.sum_eq_zero hz
  rw [hsum] at hzero
  exact hn (by omega)

def total (c : Tile → ℤ) (t : Fin 256 → Tile) : ℤ := ∑ y, c (t y)

noncomputable def exceptional (c : Tile → ℤ) (t : Fin 256 → Tile) : ℝ :=
  (total c t : ℝ) / 1024

private theorem absSumLE {ι : Type*} (s : Finset ι) (g : ι → ℤ) :
    |∑ i ∈ s, g i| ≤ ∑ i ∈ s, |g i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (abs_add_le _ _).trans (add_le_add (le_refl _) ih)

theorem mass (t : Fin 256 → Tile) (hm : ∀ y, count (t y) = count (orig y)) :
    |exceptional A t| + |exceptional B t| ≤ 41 / 64 := by
  have hi : |total A t| + |total B t| ≤ 656 := calc
    _ ≤ (∑ y, |A (t y)|) + (∑ y, |B (t y)|) :=
      add_le_add (absSumLE _ _) (absSumLE _ _)
    _ = ∑ y, (|A (t y)| + |B (t y)|) := Finset.sum_add_distrib.symm
    _ ≤ ∑ y : Fin 256, allowance (count (orig y)) := by
      apply Finset.sum_le_sum
      intro y _
      rw [← hm y]
      exact (tileFacts _).1
    _ = 656 := allowanceSum
  have hr : |(total A t : ℝ)| + |(total B t : ℝ)| ≤ 656 := by exact_mod_cast hi
  simp only [exceptional, abs_div, abs_of_nonneg (show (0 : ℝ) ≤ 1024 by norm_num)]
  linarith

theorem strictBound {w d : ℝ} (hd : w ^ 2 + 4 ≤ d) :
    3 / 2 + 41 / 64 * w < Real.sqrt d := by
  have hd0 : 0 ≤ d := by nlinarith [sq_nonneg w]
  by_contra! h
  have hm := mul_self_le_mul_self (Real.sqrt_nonneg d) h
  nlinarith [Real.sq_sqrt hd0, sq_nonneg (24 * w - 41), sq_nonneg w]

theorem noWin (t : Fin 256 → Tile) (hm : ∀ y, count (t y) = count (orig y))
    (ht : t 255 = anti (t 0)) (H K d : ℝ) (hH : 0 ≤ H) (hK : 0 ≤ K)
    (capA : ∀ s ∈ masks, numer A t s ≠ 0 → H ^ 2 + (size s : ℝ) ≤ d)
    (capB : ∀ s ∈ masks, numer B t s ≠ 0 → K ^ 2 + (size s : ℝ) ≤ d) :
    3 / 2 + H * exceptional A t + K * exceptional B t < Real.sqrt d := by
  obtain ⟨s, hs, hsa⟩ := forced t hm A (fun u h => ((tileFacts u).2.1 h).1)
    (fun u h => ((tileFacts u).2.2 h).1) (by rw [ht, (antiFacts _).1])
  obtain ⟨v, hv, hvb⟩ := forced t hm B (fun u h => ((tileFacts u).2.1 h).2)
    (fun u h => ((tileFacts u).2.2 h).2) (by rw [ht, (antiFacts _).2])
  have hs4 : (4 : ℝ) ≤ size s := by exact_mod_cast masksLarge s hs
  have hv4 : (4 : ℝ) ≤ size v := by exact_mod_cast masksLarge v hv
  have hd : (max H K) ^ 2 + 4 ≤ d := by
    rcases le_total H K with h | h
    · rw [max_eq_right h]
      linarith [capB v hv hvb]
    · rw [max_eq_left h]
      linarith [capA s hs hsa]
  have ha : H * exceptional A t ≤ max H K * |exceptional A t| :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) hH).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
  have hb : K * exceptional B t ≤ max H K * |exceptional B t| :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) hK).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
  have he := mul_le_mul_of_nonneg_left (mass t hm) (hH.trans (le_max_left H K))
  apply lt_of_le_of_lt _ (strictBound hd)
  nlinarith only [ha, hb, he]

end TileResynthesis

-- from e03/library/l05
abbrev RepairCell := Fin 5 × Fin 6

def repairK (n k h : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (k+1), (-1 : ℤ)^i * (Nat.choose h i : ℤ) *
    (Nat.choose (n-h) (k-i) : ℤ)

def repairPhi (p c : RepairCell) : ℤ :=
  repairK 4 p.1 c.1 * repairK 5 p.2 c.2

def repairMass (c : RepairCell) : ℤ :=
  (Nat.choose 4 c.1 : ℤ) * (Nat.choose 5 c.2 : ℤ)

def repairL (c : RepairCell) : ℤ :=
  13 - 4 * (c.1.val : ℤ) - 2 * (c.2.val : ℤ)

def repairRows (d : ℕ) : Finset (RepairCell × ℤ) :=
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

def repairResidual (d : ℕ) (c : RepairCell) : ℤ :=
  60 * repairL c - ∑ q ∈ repairRows d, q.2 * repairPhi q.1 c

def repairBound (d : ℕ) : ℤ :=
  ∑ c : RepairCell, |repairMass c * repairResidual d c|

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem repair_check : ∀ d : Fin 22,
    (∀ q ∈ repairRows d.val, d.val < 4*q.1.1.val + q.1.2.val) ∧
    repairBound d.val ^ 2 ≤ (30720 : ℤ)^2 * (d.val : ℤ) := by
  decide

theorem repair_layer_bound (d : Fin 22) (g : RepairCell → ℝ)
    (hg : ∀ c, |g c| ≤ 1)
    (hz : ∀ p : RepairCell, d.val < 4*p.1.val + p.2.val →
      ∑ c : RepairCell, g c * (repairMass c : ℝ) * (repairPhi p c : ℝ) = 0) :
    (∑ c : RepairCell, g c * (repairMass c : ℝ) * (repairL c : ℝ)) ≤
      512 * Real.sqrt (d.val : ℝ) := by
  have hz' : (∑ c : RepairCell, ∑ q ∈ repairRows d.val,
      (q.2 : ℝ) * (g c * (repairMass c : ℝ) * (repairPhi q.1 c : ℝ))) = 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro q hq
    rw [← Finset.mul_sum, hz q.1 ((repair_check d).1 q hq), mul_zero]
  have heq : (∑ c : RepairCell, g c * (repairMass c : ℝ) *
      (repairResidual d.val c : ℝ)) =
      60 * ∑ c : RepairCell, g c * (repairMass c : ℝ) * (repairL c : ℝ) := by
    calc
      _ = ∑ c : RepairCell, ((60 : ℝ) * (g c * (repairMass c : ℝ) *
            (repairL c : ℝ)) - ∑ q ∈ repairRows d.val, (q.2 : ℝ) *
            (g c * (repairMass c : ℝ) * (repairPhi q.1 c : ℝ))) := by
              apply Finset.sum_congr rfl
              intro c _
              simp [repairResidual, mul_sub, Finset.mul_sum, Finset.sum_mul,
                mul_comm, mul_left_comm, mul_assoc]
      _ = _ := by rw [Finset.sum_sub_distrib, hz', sub_zero, Finset.mul_sum]
  have hu : (∑ c : RepairCell, g c * (repairMass c : ℝ) *
      (repairResidual d.val c : ℝ)) ≤ (repairBound d.val : ℝ) := by
    calc
      _ ≤ ∑ c : RepairCell, |((repairMass c * repairResidual d.val c : ℤ) : ℝ)| := by
        apply Finset.sum_le_sum
        intro c _
        rw [Int.cast_mul, mul_assoc]
        exact (le_abs_self _).trans (by
          rw [abs_mul]
          simpa using mul_le_mul_of_nonneg_right (hg c)
            (abs_nonneg ((repairMass c : ℝ) * (repairResidual d.val c : ℝ))))
      _ = _ := by simp [repairBound]
  have hsq : (repairBound d.val : ℝ)^2 ≤ (30720 : ℝ)^2 * (d.val : ℝ) := by
    exact_mod_cast (repair_check d).2
  have hb : (repairBound d.val : ℝ) ≤ 30720 * Real.sqrt (d.val : ℝ) := by
    by_contra! h
    have hlt := mul_self_lt_mul_self
      (show 0 ≤ 30720 * Real.sqrt (d.val : ℝ) by positivity) h
    nlinarith only [hsq, hlt, Real.sq_sqrt (Nat.cast_nonneg d.val : (0:ℝ) ≤ d.val)]
  linarith only [heq, hu, hb]

-- from e04/library/l00
private theorem q4_char_laplacian {n : ℕ} (s : Finset (Fin n)) (x : Cube (Fin n)) :
    ∑ i, (character s x - character s (cutToggle i x)) =
      2 * (s.card : ℝ) * character s x := by
  classical
  have he (i : Fin n) : character s x - character s (cutToggle i x) =
      if i ∈ s then 2 * character s x else 0 := by
    rw [cut_toggle_char]
    by_cases hi : i ∈ s <;> simp [hi] <;> ring
  simp_rw [he]
  simp [nsmul_eq_mul] <;> ring

-- from e04/library/l01
private noncomputable def delayIndex (n : ℕ) :
    Cube (Fin (n+1)) ≃ Bool × Fin (2^n) := by
  let e : Cube (Fin (n+1)) ≃ Bool × Cube (Fin n) :=
    { toFun := fun x => (x 0, fun i => x i.succ)
      invFun := fun z => Fin.cons z.1 z.2
      left_inv := by
        intro x
        funext j
        refine Fin.cases ?_ (fun i => ?_) j <;> rfl
      right_inv := by intro z; cases z; rfl }
  let t : Cube (Fin n) ≃ Fin (2^n) :=
    Fintype.equivOfCardEq (by simp [Cube])
  exact e.trans ((Equiv.refl Bool).prodCongr t)

private theorem delayIndex_bit (n : ℕ) (x : Cube (Fin (n+1))) :
    (delayIndex n x).1 = x 0 := rfl

private theorem delay_count (m a : ℕ) :
    (∑ j : Fin m, if j.val < a then (-1 : ℝ) else 1) =
      (m : ℝ) - 2*(min m a : ℕ) := by
  induction m generalizing a with
  | zero => simp
  | succ m ih =>
    cases a with
    | zero => simp
    | succ a =>
      have he : min m.succ a.succ = (min m a).succ := by omega
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Nat.zero_lt_succ, ite_true, Fin.val_succ,
        Nat.succ_lt_succ_iff, ih, he, Nat.cast_succ]
      ring

private def delayVal (m a : ℕ) (z : Bool × Fin m) : ℝ :=
  if z.2.val < (if z.1 then a else a-m) then -1 else 1

private theorem delay_sums (m a : ℕ) (ha : a ≤ 2*m) :
    (∑ z : Bool × Fin m, delayVal m a z) = 2*(m:ℝ) - 2*a ∧
    (∑ z : Bool × Fin m, delayVal m a z * sign z.1) =
      2*(min a (2*m-a) : ℕ) := by
  have h (b : Bool) : (∑ j : Fin m, delayVal m a (b,j)) =
      (m : ℝ) - 2*(min m (if b then a else a-m) : ℕ) := by
    exact delay_count m (if b then a else a-m)
  have hs (b : Bool) : (∑ j : Fin m, delayVal m a (b,j) * sign b) =
      ((m : ℝ) - 2*(min m (if b then a else a-m) : ℕ)) * sign b := by
    rw [← Finset.sum_mul, h]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, h, hs]
  by_cases ham : a ≤ m
  · have hmin : min a (2*m-a) = a := min_eq_left (by omega)
    constructor <;> simp [sign, hmin, min_eq_right ham, Nat.sub_eq_zero_of_le ham] <;> ring
  · have hmin : min a (2*m-a) = 2*m-a := min_eq_right (by omega)
    have hma : m ≤ a := by omega
    have hrem : a-m ≤ m := by omega
    constructor <;> simp [sign, hmin, min_eq_left hma, min_eq_right hrem,
      Nat.cast_sub hma, Nat.cast_sub ha] <;> ring

private theorem delay_seed_at {n m : ℕ} (hm : 0 < m) (a : ℕ) (ha : a ≤ 2*m)
    (e : Cube (Fin (n+1)) ≃ Bool × Fin m) (he : ∀ x, (e x).1 = x 0) :
    let f := fun x => delayVal m a (e x)
    let q : ℝ := a / (2*(m:ℝ))
    IsBoolean f ∧ average f = 1-2*q ∧ fourierCoeff f {0} = 2*min q (1-q) := by
  let f := fun x => delayVal m a (e x)
  change IsBoolean f ∧ average f = 1-2*((a:ℝ)/(2*(m:ℝ))) ∧
    fourierCoeff f {0} = 2*min ((a:ℝ)/(2*(m:ℝ))) (1-(a:ℝ)/(2*(m:ℝ)))
  have hcN : Fintype.card (Cube (Fin (n+1))) = 2*m := by
    simpa only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] using
      Fintype.card_congr e
  have hc : (Fintype.card (Cube (Fin (n+1))) : ℝ) = 2*(m:ℝ) := by
    exact_mod_cast hcN
  obtain ⟨h₀,h₁⟩ := delay_sums m a ha
  have hsum : (∑ x, f x) = 2*(m:ℝ) - 2*a :=
    (e.sum_comp (delayVal m a)).trans h₀
  have hcorr : (∑ x, f x * character ({0} : Finset (Fin (n+1))) x) =
      2*(min a (2*m-a) : ℕ) := by
    simpa only [f, character, Finset.prod_singleton, he] using
      ((e.sum_comp (fun z => delayVal m a z * sign z.1)).trans h₁)
  have hmr : 0 < (m:ℝ) := by exact_mod_cast hm
  have hd : 0 < 2*(m:ℝ) := by positivity
  refine ⟨?_, ?_, ?_⟩
  · intro x
    by_cases hx : (e x).2.val < (if (e x).1 then a else a-m)
    · exact Or.inl (if_pos hx)
    · exact Or.inr (if_neg hx)
  · rw [average, hc, hsum]
    field_simp [hmr.ne'] <;> ring
  · rw [coeffAvg (inferInstance : Fintype (Cube (Fin (n+1)))), average, hc, hcorr]
    have hrem : ((2*m-a : ℕ):ℝ)/(2*(m:ℝ)) = 1-(a:ℝ)/(2*(m:ℝ)) := by
      rw [Nat.cast_sub ha, Nat.cast_mul, Nat.cast_ofNat]
      field_simp [hmr.ne'] <;> ring
    rw [← hrem]
    rcases le_total a (2*m-a) with h | h
    · have h' : (a:ℝ) ≤ ((2*m-a : ℕ):ℝ) := by exact_mod_cast h
      rw [min_eq_left h, min_eq_left (div_le_div_of_nonneg_right h' hd.le)]
      ring
    · have h' : ((2*m-a : ℕ):ℝ) ≤ (a:ℝ) := by exact_mod_cast h
      rw [min_eq_right h, min_eq_right (div_le_div_of_nonneg_right h' hd.le)]
      ring

theorem delay_dyadic_seed (n a : ℕ) (ha : a ≤ 2 * 2^n) :
    let q : ℝ := a / (2*((2^n : ℕ):ℝ))
    ∃ f : Cube (Fin (n+1)) → ℝ, IsBoolean f ∧
      average f = 1-2*q ∧ fourierCoeff f {0} = 2*min q (1-q) := by
  exact ⟨_, delay_seed_at (by positivity : 0 < (2:ℕ)^n) a ha
    (delayIndex n) (delayIndex_bit n)⟩

-- from e04/library/l02
private def delayReflect {ι : Type*} (mask : Cube ι) : Cube ι ≃ Cube ι := by
  let g (x : Cube ι) (i : ι) := if mask i then !(x i) else x i
  have inv (x : Cube ι) : g (g x) = x := by
    funext i
    cases h : mask i <;> simp [g, h]
  exact ⟨g, g, inv, inv⟩

private theorem delay_reflect_char {ι : Type*} (mask x : Cube ι) (s : Finset ι) :
    character s x = character s mask * character s (delayReflect mask x) := by
  unfold character
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  cases h : mask i <;> cases b : x i <;> norm_num [delayReflect, sign, h, b]

private theorem delay_reflect_laws {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Cube ι → ℝ) (mask : Cube ι) :
    average (fun x => f (delayReflect mask x)) = average f ∧
    ∀ s : Finset ι, fourierCoeff (fun x => f (delayReflect mask x)) s =
      character s mask * fourierCoeff f s := by
  let e := delayReflect mask
  constructor
  · unfold average
    rw [(delayReflect mask).sum_comp f]
  · intro s
    let G (x : Cube ι) := f x * character s x
    have pt (x : Cube ι) :
        f (e x) * character s x = character s mask * G (e x) :=
      calc
        _ = f (e x) * (character s mask * character s (e x)) :=
          congrArg (f (e x) * ·) (delay_reflect_char mask x s)
        _ = _ := by dsimp only [G]; ring
    simp only [coeffAvg (inferInstance : Fintype (Cube ι)), average]
    change _ * (∑ x, f (e x) * character s x) = character s mask * (_ * ∑ x, G x)
    simp_rw [pt]
    rw [← Finset.mul_sum, e.sum_comp G]
    ring

-- from e04/library/l03
private theorem cap_lt_triple {t D : ℝ} (ht : 2 ≤ t)
    (hwin : Real.sqrt D < t - 2 + 95/32) : D < 2*t^2+1 := by
  by_contra! h
  have hd : 0 ≤ D := (show 0 ≤ 2*t^2+1 by positivity).trans h
  have hlt : Real.sqrt D < t+1 := by linarith only [hwin]
  have hsq := mul_self_lt_mul_self (Real.sqrt_nonneg D) hlt
  have ht0 : 0 ≤ t := by linarith only [ht]
  nlinarith only [Real.sq_sqrt hd, hsq, h, mul_nonneg ht0 (sub_nonneg.mpr ht)]

-- from e05/library/l00
private def packLift {ι : Type*} [DecidableEq ι] (z : ι) (t : Finset ι) : Finset ι :=
  if Even t.card then insert z t else t

private theorem pack_sign_sq (b : Bool) : sign b * sign b = 1 := by
  cases b <;> norm_num [sign]

private theorem pack_sign_pow (b : Bool) (k : ℕ) :
    sign b ^ k = if Even k then 1 else sign b := by
  rcases Nat.even_or_odd k with ⟨j,h⟩ | ⟨j,h⟩
  · rw [if_pos (show Even k from ⟨j,h⟩),h,pow_add]
    simp only [← mul_pow, pack_sign_sq, one_pow]
  · have hn : ¬ Even k := by rintro ⟨a,ha⟩; omega
    rw [if_neg hn,h,pow_succ,pow_mul]
    simp [pow_two, pack_sign_sq]

private theorem pack_lift_char {ι : Type*} [DecidableEq ι] (z : ι)
    (t : Finset ι) (hz : z ∉ t) (x : Cube ι) :
    sign (x z) * (sign (x z) ^ t.card * character t x) =
      character (packLift z t) x := by
  rw [pack_sign_pow]
  by_cases h : Even t.card
  · simp [packLift,h,ch_ins hz]
  · simp [packLift,h,← mul_assoc,pack_sign_sq]

private def packHit {ι : Type*} (s : Finset ι) (mask : Cube ι) (z : ι)
    (x : Cube ι) : Prop :=
  ∀ i ∈ s, sign (mask i) * (sign (x z) * sign (x i)) = 1

private noncomputable def packTerm {ι : Type*} (s : Finset ι) (mask : Cube ι)
    (z : ι) (x : Cube ι) : ℝ := by
  classical
  exact if packHit s mask z x then sign (x z) else 0

private theorem pack_expand {ι : Type*} [DecidableEq ι] (z : ι) (s : Finset ι)
    (hz : z ∉ s) (mask x : Cube ι) :
    packTerm s mask z x =
      (2 : ℝ)⁻¹ ^ s.card * ∑ t ∈ s.powerset,
        character t mask * character (packLift z t) x := by
  classical
  let L (i : ι) := sign (mask i) * (sign (x z) * sign (x i))
  have hl (i : ι) : L i = 1 ∨ L i = -1 := by
    cases a : mask i <;> cases b : x z <;> cases c : x i <;>
      norm_num [L,sign,a,b,c]
  have hprod : ∏ i ∈ s, (1 + L i) =
      if packHit s mask z x then (2 : ℝ)^s.card else 0 := by
    by_cases h : packHit s mask z x
    · rw [if_pos h]
      calc
        _ = ∏ _i ∈ s, (2 : ℝ) := Finset.prod_congr rfl fun i hi => by
          rw [show L i = 1 from h i hi]; norm_num
        _ = _ := by simp
    · rw [if_neg h]
      unfold packHit at h
      push_neg at h
      obtain ⟨i,hi,hh⟩ := h
      exact Finset.prod_eq_zero hi (by rw [(hl i).resolve_left hh]; norm_num)
  have he (t : Finset ι) (ht : t ∈ s.powerset) :
      sign (x z) * (∏ i ∈ t, L i) = character t mask * character (packLift z t) x := by
    have hzt : z ∉ t := fun hm => hz (Finset.mem_powerset.mp ht hm)
    rw [← pack_lift_char z t hzt x]
    simp only [L,Finset.prod_mul_distrib,Finset.prod_const,character]
    ring
  have hex : ∏ i ∈ s, (1 + L i) = ∑ t ∈ s.powerset, ∏ i ∈ t, L i :=
    Finset.prod_one_add s
  rw [← Finset.sum_congr rfl he, ← Finset.mul_sum, ← hex, hprod]
  by_cases h : packHit s mask z x
  · rw [if_pos h,packTerm,if_pos h, mul_left_comm, inv_pow, inv_mul_cancel₀ (by positivity), mul_one]
  · simp [packTerm,h]

private theorem pack_coeff_scale {ι : Type*} [Fintype ι] (a : ℝ)
    (f : Cube ι → ℝ) (S : Finset ι) :
    fourierCoeff (fun x => a * f x) S = a * fourierCoeff f S := by
  classical
  simp only [coeffAvg (inferInstance : Fintype (Cube ι)), mul_assoc]
  exact cut_avg_scale _ _

private theorem pack_coeff_sum {ι κ : Type*} [Fintype ι] (U : Finset κ)
    (f : κ → Cube ι → ℝ) (S : Finset ι) :
    fourierCoeff (fun x => ∑ j ∈ U, f j x) S = ∑ j ∈ U, fourierCoeff (f j) S := by
  classical
  simp only [coeffAvg (inferInstance : Fintype (Cube ι)), Finset.sum_mul]
  exact cut_avg_sum U (fun j x => f j x * character S x)

private theorem pack_coeff_ch {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s t : Finset ι) : fourierCoeff (character s) t = if s = t then 1 else 0 := by
  rw [coeffAvg (inferInstance : Fintype (Cube ι))]
  exact cut_orth s t

private theorem pack_coeff_at {ι : Type*} [Fintype ι] [DecidableEq ι] (z : ι)
    (s : Finset ι) (hz : z ∉ s) (mask : Cube ι) (S : Finset ι) :
    fourierCoeff (packTerm s mask z) S =
      if S.erase z ⊆ s ∧ packLift z (S.erase z) = S then
        (2 : ℝ)⁻¹ ^ s.card * character (S.erase z) mask else 0 := by
  classical
  have hf := funext (pack_expand z s hz mask)
  rw [hf, pack_coeff_scale, pack_coeff_sum]
  simp only [pack_coeff_scale, pack_coeff_ch, mul_ite, mul_one, mul_zero]
  have hu (u : Finset ι) (hs : u ∈ s.powerset) (h : packLift z u = S) : u = S.erase z := by
    have hn : z ∉ u := fun hm => hz (Finset.mem_powerset.mp hs hm)
    rw [← h]
    by_cases he : Even u.card <;> simp [packLift,he,hn]
  by_cases h : S.erase z ⊆ s ∧ packLift z (S.erase z) = S
  · rw [if_pos h,Finset.sum_eq_single (S.erase z),if_pos h.2]
    · intro u hs hn
      exact if_neg (fun he => hn (hu u hs he))
    · intro hn
      exact (hn (Finset.mem_powerset.mpr h.1)).elim
  · rw [if_neg h,Finset.sum_eq_zero,mul_zero]
    intro u hs
    apply if_neg
    intro he
    have ha := hu u hs he
    exact h ⟨ha ▸ Finset.mem_powerset.mp hs, ha ▸ he⟩

private theorem pack_term_singleton {ι : Type*} [Fintype ι] [DecidableEq ι] (z : ι)
    (s : Finset ι) (hz : z ∉ s) (mask : Cube ι) (i : ι) :
    fourierCoeff (packTerm s mask z) {i} =
      (2 : ℝ)⁻¹ ^ s.card * (if i = z then 1 else if i ∈ s then sign (mask i) else 0) := by
  rw [pack_coeff_at z s hz]
  by_cases hi : i = z
  · subst i
    simp [packLift,character]
  · have her : ({i} : Finset ι).erase z = {i} :=
      Finset.erase_eq_of_notMem (by simpa using Ne.symm hi)
    by_cases hs : i ∈ s <;> simp [packLift,character,her,hi,hs]

private noncomputable def packGate {ι κ : Type*} [Fintype κ] (z : ι)
    (s : κ → Finset ι) (m : κ → Cube ι) (x : Cube ι) : ℝ :=
  sign (x z) - 2 * ∑ a, packTerm (s a) (m a) z x

private theorem pack_gate_coeff {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (z : ι) (s : κ → Finset ι) (m : κ → Cube ι) (S : Finset ι) :
    fourierCoeff (packGate z s m) S =
      (if ({z} : Finset ι) = S then 1 else 0) -
        2 * ∑ a, fourierCoeff (packTerm (s a) (m a) z) S := by
  classical
  have sub (f g : Cube ι → ℝ) :
      fourierCoeff (fun x => f x - g x) S = fourierCoeff f S - fourierCoeff g S := by
    simp only [coeffAvg (inferInstance : Fintype (Cube ι)),average,sub_mul,
      Finset.sum_sub_distrib,mul_sub]
  have hid : (fun x : Cube ι => sign (x z)) = character {z} := by
    funext x; simp [character]
  unfold packGate
  rw [sub, hid, pack_coeff_ch, pack_coeff_scale, pack_coeff_sum]

private theorem pack_bit_unique (a b c d : Bool)
    (h : sign a * (sign c * sign d) = 1) (k : sign b * (sign c * sign d) = 1) :
    a = b := by
  cases a <;> cases b <;> cases c <;> cases d <;> norm_num [sign] at *

private theorem pack_gate_spec {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (z : ι) (s : κ → Finset ι) (m : κ → Cube ι) (k : ℕ) (hk : Odd k)
    (hz : ∀ a, z ∉ s a) (hw : ∀ a, (s a).card ≤ k)
    (hd : ∀ a b, a ≠ b → ∃ i, i ∈ s a ∧ i ∈ s b ∧ m a i ≠ m b i) :
    IsBoolean (packGate z s m) ∧ average (packGate z s m) = 0 ∧
    fourierDegree (packGate z s m) ≤ k ∧
    singletonSum (packGate z s m) =
      1 - 2 * ∑ a, (2 : ℝ)⁻¹ ^ (s a).card * (1 + ∑ i ∈ s a, sign (m a i)) := by
  classical
  refine ⟨?_,?_,?_,?_⟩
  · intro x
    have unique {a b : κ} (ha : packHit (s a) (m a) z x)
        (hb : packHit (s b) (m b) z x) : a = b := by
      by_contra hn
      obtain ⟨i,hia,hib,hm⟩ := hd a b hn
      exact hm (pack_bit_unique _ _ _ _ (ha i hia) (hb i hib))
    by_cases h : ∃ a, packHit (s a) (m a) z x
    · obtain ⟨a,ha⟩ := h
      have ht : (∑ j, packTerm (s j) (m j) z x) = sign (x z) := by
        rw [Finset.sum_eq_single a]
        · simp [packTerm,ha]
        · intro b _ hba
          have hn : ¬packHit (s b) (m b) z x := fun hb => hba (unique hb ha)
          simp [packTerm,hn]
        · simp
      unfold packGate
      rw [ht]
      cases he : x z <;> norm_num [sign]
    · have hn (a : κ) : ¬ packHit (s a) (m a) z x := fun ha => h ⟨a,ha⟩
      cases he : x z <;> simp [packGate,packTerm,hn,he,sign]
  · have hzero (a : κ) : fourierCoeff (packTerm (s a) (m a) z) ∅ = 0 := by
      rw [pack_coeff_at z (s a) (hz a) (m a)]
      simp [packLift]
    have hc : fourierCoeff (packGate z s m) ∅ = 0 := by simp [pack_gate_coeff,hzero]
    rw [coeffAvg (inferInstance : Fintype (Cube ι))] at hc
    simpa [character] using hc
  · apply Finset.sup_le
    intro S hm
    by_contra! hbig
    obtain ⟨v,hv⟩ := hk
    have hne : ({z} : Finset ι) ≠ S := by
      rintro rfl
      simp only [Finset.card_singleton] at hbig
      omega
    have hzero (a : κ) : fourierCoeff (packTerm (s a) (m a) z) S = 0 := by
      rw [pack_coeff_at z (s a) (hz a) (m a)]
      apply if_neg
      rintro ⟨hsub,heq⟩
      have hcard := (Finset.card_le_card hsub).trans (hw a)
      by_cases he : Even (S.erase z).card
      · rw [packLift,if_pos he] at heq
        have hh := congrArg Finset.card heq
        rw [Finset.card_insert_of_notMem (Finset.notMem_erase z S)] at hh
        obtain ⟨u,hu⟩ := he
        omega
      · rw [packLift,if_neg he] at heq
        have hh := congrArg Finset.card heq
        omega
    exact (Finset.mem_filter.mp hm).2 (by simp [pack_gate_coeff,hne,hzero])
  · have selfsum (a : κ) : (∑ i : ι, fourierCoeff (packTerm (s a) (m a) z) {i}) =
        (2 : ℝ)⁻¹ ^ (s a).card * (1 + ∑ i ∈ s a, sign (m a i)) := by
      simp_rw [pack_term_singleton z (s a) (hz a) (m a)]
      rw [← Finset.mul_sum]
      congr 1
      have split (i : ι) : (if i = z then 1 else if i ∈ s a then sign (m a i) else 0) =
          (if i = z then 1 else 0) + (if i ∈ s a then sign (m a i) else 0) := by
        by_cases h : i = z <;> simp [h,hz a]
      simp_rw [split]
      rw [Finset.sum_add_distrib]
      have hfilter : Finset.univ.filter (fun i => i ∈ s a) = s a := by ext; simp
      simp [← Finset.sum_filter,hfilter]
    have hs : (∑ i : ι, ∑ a : κ, fourierCoeff (packTerm (s a) (m a) z) {i}) =
        ∑ a : κ, ∑ i : ι, fourierCoeff (packTerm (s a) (m a) z) {i} := Finset.sum_comm
    unfold singletonSum
    simp_rw [pack_gate_coeff]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hs]
    simp_rw [selfsum]
    simp

private def packNineS (a : Fin 9) : Finset (Fin 10) :=
  Finset.univ.filter fun i => i.val < 9 ∧ (i.val + 9 - a.val) % 9 ≤ 4

private def packNineM (a : Fin 9) (i : Fin 10) : Bool := decide (i.val ≠ a.val)

theorem packing_quintic_example :
    ∃ f : Cube (Fin 10) → ℝ, IsBoolean f ∧ average f = 0 ∧
      fourierDegree f ≤ 5 ∧ singletonSum f = 17 / 8 := by
  have facts : ∀ a : Fin 9, (9 : Fin 10) ∉ packNineS a ∧ (packNineS a).card = 5 ∧
      ((packNineS a).filter (fun i => packNineM a i = false)).card = 1 := by decide
  have conflict : ∀ a b : Fin 9, a ≠ b → ∃ i, i ∈ packNineS a ∧ i ∈ packNineS b ∧
      packNineM a i ≠ packNineM b i := by decide
  have hc (a : Fin 9) := (facts a).2.1
  have hsum (a : Fin 9) : (∑ i ∈ packNineS a, sign (packNineM a i)) = -3 := by
    have pt (i : Fin 10) : sign (packNineM a i) =
        (if packNineM a i = false then (2 : ℝ) else 0) - 1 := by
      cases packNineM a i <;> norm_num [sign]
    simp_rw [pt]
    rw [Finset.sum_sub_distrib, ← Finset.sum_filter]
    norm_num [hc,(facts a).2.2]
  obtain ⟨hb,hm,hw,hA⟩ := pack_gate_spec (9 : Fin 10) packNineS packNineM 5
    (by decide) (fun a => (facts a).1) (fun a => (hc a).le) conflict
  refine ⟨_,hb,hm,hw,?_⟩
  rw [hA]
  norm_num [hc,hsum]

-- from e06/library/l00
noncomputable def cubicTriSquare (x y z : ℝ) : ℝ :=
  (1 + x*y + y*z + z*x)^2 / 4

private theorem cubicTri_reduce (x y z : ℝ)
    (hx : x^2 = 1) (hy : y^2 = 1) (hz : z^2 = 1) :
    cubicTriSquare x y z = 1 + x*y + y*z + z*x := by
  unfold cubicTriSquare
  linear_combination ((y^2 + 1 + 2*y*z)/4)*hx +
    ((z^2 + 1 + 2*z*x)/4)*hy + ((x^2 + 1 + 2*x*y)/4)*hz

theorem cubic_triangle_sos_identity {ι α : Type*} [Fintype ι] [Fintype α]
    (F A : ℝ) (a h : ι → ℝ) (q : ι → ι → ℝ) (l r : ι → α → ℝ)
    (hF : F^2 = 1) (hp : ∀ i, (F - 2*h i)^2 = 1)
    (hq : ∀ i j, (q i j)^2 = 1)
    (hl : ∀ i x, (l i x)^2 = 1) (hr : ∀ i x, (r i x)^2 = 1)
    (hA : ∑ i, a i = A) (hH : ∑ i, h i = 3*F - 2*A)
    (hrow : ∀ i, (∑ j, (q i j - (F - 2*h i))) =
      10*h i - 8*a i - 2*(3*F - 2*A))
    (hm : ∀ i, average (fun x => (r i x - l i x)/2) = a i)
    (he : (∑ i, average (fun x => ((r i x - l i x)/2)^2)) =
      3 - 2 * ∑ i, (a i)^2) :
    8*A^2 +
      (∑ i, ∑ j, cubicTriSquare F (-(F - 2*h i)) (q i j))/2 +
      (∑ i, average (fun x => cubicTriSquare (F - 2*h i) (l i x) (-(r i x)))) +
      (∑ i, (h i + 2*a i)^2) = 21 := by
  classical
  let U := ∑ i, h i * a i
  let Q := ∑ i, (a i)^2
  let d (i : ι) (x : α) := (r i x - l i x)/2
  have hd (i : ι) : average (d i) = a i := hm i
  have hE : (∑ i, average (fun x => (d i x)^2)) = 3 - 2*Q := he
  have hh (i : ι) : (h i)^2 = F*h i := by nlinarith only [hp i, hF]
  have loc (i j : ι) : cubicTriSquare F (-(F - 2*h i)) (q i j) =
      (2*h i)*(q i j - (F - 2*h i)) := by
    rw [cubicTri_reduce _ _ _ hF (by nlinarith only [hp i]) (hq i j)]
    nlinarith only [hp i]
  have row (i : ι) : (∑ j, cubicTriSquare F (-(F - 2*h i)) (q i j)) =
      (20*F)*h i - 16*(h i*a i) - (4*(3*F-2*A))*h i := by
    simp_rw [loc]
    rw [← Finset.mul_sum, hrow]
    nlinarith only [hh i]
  have S₁ : (∑ i, ∑ j, cubicTriSquare F (-(F - 2*h i)) (q i j)) =
      (20*F)*(3*F-2*A) - 16*U - (4*(3*F-2*A))*(3*F-2*A) := by
    simp_rw [row]
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hH, U]
  have rnd (i : ι) (x : α) :
      cubicTriSquare (F - 2*h i) (l i x) (-(r i x)) =
      2*(d i x)^2 - (2*(F - 2*h i))*d i x := by
    rw [cubicTri_reduce _ _ _ (hp i) (hl i x) (by nlinarith only [hr i x])]
    dsimp only [d]
    nlinarith only [hl i x, hr i x]
  have subavg (u v : α → ℝ) :
      average (fun x => u x - v x) = average u - average v := by
    unfold average
    rw [Finset.sum_sub_distrib, mul_sub]
  have erow (i : ι) :
      average (fun x => cubicTriSquare (F - 2*h i) (l i x) (-(r i x))) =
      2*average (fun x => (d i x)^2) - (2*F)*a i + 4*(h i*a i) := by
    simp_rw [rnd]
    rw [subavg (fun x => 2*(d i x)^2) (fun x => (2*(F - 2*h i))*d i x),
      cut_avg_scale 2 (fun x => (d i x)^2), cut_avg_scale (2*(F - 2*h i)) (d i), hd]
    ring
  have S₂ : (∑ i, average (fun x => cubicTriSquare (F - 2*h i) (l i x) (-(r i x)))) =
      2*(3-2*Q) - (2*F)*A + 4*U := by
    simp_rw [erow]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hA, hE, U]
  have wrow (i : ι) : (h i+2*a i)^2 =
      F*h i + 4*(h i*a i) + 4*(a i)^2 := by nlinarith only [hh i]
  have S₃ : (∑ i, (h i+2*a i)^2) = F*(3*F-2*A) + 4*U + 4*Q := by
    simp_rw [wrow]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hH, U, Q]
  rw [S₁, S₂, S₃]
  nlinarith only [hF]

-- from e07/library/l00
noncomputable def parityChartProj {ι : Type*} [Fintype ι]
    (L : Finset (Finset ι)) (g : Cube ι → ℝ) (x : Cube ι) : ℝ :=
  ∑ s ∈ L, fourierCoeff g s * character s x

noncomputable def parityChartTransfer {ι : Type*} [Fintype ι]
    (L : Finset (Finset ι)) (g : Cube ι → ℝ) (x : Cube ι) : ℝ :=
  2 * parityChartProj L g x - g x

private theorem parityChart_proj_coeff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : Finset (Finset ι)) (g : Cube ι → ℝ) (t : Finset ι) :
    fourierCoeff (parityChartProj L g) t =
      if t ∈ L then fourierCoeff g t else 0 := by
  classical
  unfold parityChartProj
  rw [pack_coeff_sum]
  simp only [pack_coeff_scale, pack_coeff_ch, mul_ite, mul_one, mul_zero]
  simp

theorem parityChart_transfer_coeff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : Finset (Finset ι)) (g : Cube ι → ℝ) (t : Finset ι) :
    fourierCoeff (parityChartTransfer L g) t =
      if t ∈ L then fourierCoeff g t else -fourierCoeff g t := by
  classical
  have sub (a b : Cube ι → ℝ) :
      fourierCoeff (fun x => a x - b x) t = fourierCoeff a t - fourierCoeff b t := by
    simp only [coeffAvg (inferInstance : Fintype (Cube ι)), average, sub_mul,
      Finset.sum_sub_distrib, mul_sub]
  unfold parityChartTransfer
  rw [sub, pack_coeff_scale, parityChart_proj_coeff]
  by_cases ht : t ∈ L <;> simp [ht] <;> ring

private theorem parityChart_inner {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : Finset (Finset ι)) (g h : Cube ι → ℝ) :
    average (fun x => parityChartProj L g x * h x) =
      ∑ t ∈ L, fourierCoeff g t * fourierCoeff h t := by
  classical
  calc
    _ = average (fun x => ∑ t ∈ L, fourierCoeff g t * (h x * character t x)) := by
      apply congrArg average
      funext x
      rw [parityChartProj, Finset.sum_mul]
      exact Finset.sum_congr rfl fun t _ => by ring
    _ = _ := by
      rw [cut_avg_sum L (fun t x => fourierCoeff g t * (h x * character t x))]
      apply Finset.sum_congr rfl
      intro t _
      rw [cut_avg_scale, coeffAvg (inferInstance : Fintype (Cube ι)) h t]

theorem parityChart_transfer_energy {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : Finset (Finset ι)) (g : Cube ι → ℝ) :
    (∑ x, (parityChartTransfer L g x)^2) = ∑ x, (g x)^2 := by
  classical
  let p := parityChartProj L g
  have eqavg : average (fun x => p x * p x) = average (fun x => p x * g x) := by
    calc
      _ = ∑ t ∈ L, fourierCoeff g t * fourierCoeff p t := parityChart_inner L g p
      _ = ∑ t ∈ L, fourierCoeff g t * fourierCoeff g t := by
        apply Finset.sum_congr rfl
        intro t ht
        rw [show fourierCoeff p t = fourierCoeff g t by
          simp [p, parityChart_proj_coeff, ht]]
      _ = _ := (parityChart_inner L g g).symm
  have hc : (Fintype.card (Cube ι) : ℝ)⁻¹ ≠ 0 := by positivity
  have eqsum : (∑ x, p x * p x) = ∑ x, p x * g x := mul_left_cancel₀ hc eqavg
  calc
    _ = ∑ x, ((4 * (p x * p x) - 4 * (p x * g x)) + (g x)^2) := by
      apply Finset.sum_congr rfl
      intro x _
      change (2 * p x - g x)^2 = _
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, eqsum]
      ring

theorem parityChart_boolean_iff_integral {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : Finset (Finset ι)) (g : Cube ι → ℝ) (hg : IsBoolean g) :
    IsBoolean (parityChartTransfer L g) ↔
      ∀ x, ∃ z : ℤ, parityChartProj L g x = (z : ℝ) := by
  classical
  constructor
  · intro ht x
    have hh := ht x
    unfold parityChartTransfer at hh
    rcases hg x with hx | hx <;> rcases hh with hy | hy
    · exact ⟨-1, by push_cast; linarith⟩
    · exact ⟨0, by push_cast; linarith⟩
    · exact ⟨0, by push_cast; linarith⟩
    · exact ⟨1, by push_cast; linarith⟩
  · intro hi
    have oddSq (k e : ℤ) (he : e = -1 ∨ e = 1) : 1 ≤ (2*k-e)^2 := by
      have hn : 2*k-e ≠ 0 := by rcases he with h | h <;> omega
      have hp := sq_pos_of_ne_zero hn
      omega
    have lb (x : Cube ι) : 1 ≤ (parityChartTransfer L g x)^2 := by
      obtain ⟨k,hk⟩ := hi x
      unfold parityChartTransfer
      rw [hk]
      rcases hg x with hx | hx
      · rw [hx]
        exact_mod_cast oddSq k (-1) (Or.inl rfl)
      · rw [hx]
        exact_mod_cast oddSq k 1 (Or.inr rfl)
    have he := parityChart_transfer_energy L g
    have hg2 (x : Cube ι) : (g x)^2 = 1 := by
      rcases hg x with h | h <;> rw [h] <;> norm_num
    simp_rw [hg2] at he
    have hz : (∑ x, ((parityChartTransfer L g x)^2 - 1)) = 0 := by
      rw [Finset.sum_sub_distrib, he, sub_self]
    intro x
    have h := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j (_ : j ∈ (Finset.univ : Finset (Cube ι))) => sub_nonneg.mpr (lb j))).mp hz
      x (Finset.mem_univ x)
    have hp : (parityChartTransfer L g x + 1) * (parityChartTransfer L g x - 1) = 0 := by
      nlinarith only [h]
    rcases mul_eq_zero.mp hp with heq | heq
    · exact Or.inl (by linarith only [heq])
    · exact Or.inr (by linarith only [heq])

-- from e08/library/l00
private noncomputable def acL (n : ℕ) (x : Cube (Fin n)) : ℝ :=
  ∑ i : Fin n, character {i} x

private theorem acL_moments (n : ℕ) :
    average (acL n) = 0 ∧ average (fun x => (acL n x)^2) = (n : ℝ) := by
  classical
  have hz (i : Fin n) : average (character ({i} : Finset (Fin n))) = 0 := by
    change average (fun x : Cube (Fin n) => character {i} x) = 0
    simpa [character] using (cut_orth ({i} : Finset (Fin n)) ∅)
  constructor
  · unfold acL
    rw [cut_avg_sum]
    simp [hz]
  · have he (x : Cube (Fin n)) : (acL n x)^2 =
        ∑ i : Fin n, ∑ j : Fin n, character {i} x * character {j} x := by
      change (∑ i : Fin n, character {i} x)^2 = _
      rw [pow_two, Finset.sum_mul]
      simp only [Finset.mul_sum]
    simp_rw [he]
    simp [cut_avg_sum, cut_orth]

private theorem ac_disintegrate {κ α : Type*} [Fintype κ] [Fintype α]
    (p : κ → ℝ) (q : κ → α → ℝ)
    (hc : ∀ x, ∑ b, p b * q b x = (Fintype.card α : ℝ)⁻¹) (h : α → ℝ) :
    (∑ b, p b * ∑ x, q b x * h x) = average h := by
  calc
    _ = ∑ b, ∑ x, (p b * q b x) * h x := by simp [Finset.mul_sum, mul_assoc]
    _ = ∑ x, ∑ b, (p b * q b x) * h x := Finset.sum_comm
    _ = average h := by simp only [← Finset.sum_mul, hc, average, Finset.mul_sum]

private theorem ac_weighted_cs {κ : Type*} [Fintype κ]
    (p u v : κ → ℝ) (hp : ∀ b, 0 ≤ p b) :
    (∑ b, p b * (u b * v b))^2 ≤
      (∑ b, p b * (u b)^2) * (∑ b, p b * (v b)^2) := by
  have H (i j : κ) : 0 ≤ (p i * (u i)^2) * (p j * (v j)^2) +
      (p i * (v i)^2) * (p j * (u j)^2) -
      2 * ((p i * (u i * v i)) * (p j * (u j * v j))) := by
    nlinarith only [mul_nonneg (mul_nonneg (hp i) (hp j))
      (sq_nonneg (u i * v j - v i * u j))]
  have hh := Finset.sum_nonneg (s := Finset.univ) fun i _ =>
    Finset.sum_nonneg (s := Finset.univ) fun j _ => H i j
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul] at hh
  nlinarith only [hh]

theorem affine_cover_variance_bound {κ : Type*} [Fintype κ] (n : ℕ)
    (f : Cube (Fin n) → ℝ) (g p : κ → ℝ) (q : κ → Cube (Fin n) → ℝ)
    (hg : IsBoolean g) (hp : ∀ b, 0 ≤ p b)
    (hq : ∀ b, ∑ x, q b x = 1)
    (hc : ∀ x, ∑ b, p b * q b x = (Fintype.card (Cube (Fin n)) : ℝ)⁻¹)
    (hm : ∀ b x, q b x ≠ 0 → f x = g b) :
    let m := fun b => ∑ x, q b x * acL n x
    let V := fun b => (∑ x, q b x * (acL n x)^2) - (m b)^2
    let D := ∑ b, p b * ((n : ℝ) - V b)
    D = ∑ b, p b * (m b)^2 ∧
      (singletonSum f)^2 ≤ (1 - (average f)^2) * D := by
  classical
  let m := fun b => ∑ x, q b x * acL n x
  let u := average f
  have hone : average (fun _ : Cube (Fin n) => (1 : ℝ)) = 1 := by simp [average]
  have hmass : ∑ b, p b = 1 := by
    simpa only [mul_one, hq, hone] using
      ac_disintegrate p q hc (fun _ => (1 : ℝ))
  have trans (h : Cube (Fin n) → ℝ) :
      (∑ b, p b * (g b * ∑ x, q b x * h x)) = average (fun x => f x * h x) := by
    rw [← ac_disintegrate p q hc]
    apply Finset.sum_congr rfl
    intro b _
    apply congrArg (p b * ·)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : q b x = 0
    · simp [hx]
    · rw [hm b x hx]
      ring
  have hgu : ∑ b, p b * g b = u := by
    simpa only [mul_one, hq, u] using trans (fun _ => 1)
  have hLA : singletonSum f = average (fun x => f x * acL n x) := by
    simp only [singletonSum, coeffAvg (inferInstance : Fintype (Cube (Fin n))),
      acL, Finset.mul_sum, cut_avg_sum]
  have hcross : ∑ b, p b * (g b * m b) = singletonSum f := (trans (acL n)).trans hLA.symm
  have hzero : (∑ b, p b * m b) = 0 :=
    (ac_disintegrate p q hc (acL n)).trans (acL_moments n).1
  have hsecond := (ac_disintegrate p q hc (fun x => (acL n x)^2)).trans (acL_moments n).2
  have hvar : (∑ b, p b * (g b - u)^2) = 1 - u^2 := by
    have pt (b : κ) : p b * (g b-u)^2 =
        p b - (2*u)*(p b*g b) + u^2*p b := by
      rcases hg b with h | h <;> rw [h] <;> ring
    simp_rw [pt]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hmass, hgu]
    ring
  have hcov : (∑ b, p b * ((g b-u)*m b)) = singletonSum f := by
    have pt (b : κ) : p b * ((g b-u)*m b) = p b * (g b*m b) - u*(p b*m b) := by ring
    simp_rw [pt]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hzero, hcross]
    ring
  have hD : (∑ b, p b * ((n : ℝ) - ((∑ x, q b x * (acL n x)^2) - (m b)^2))) =
      ∑ b, p b * (m b)^2 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hmass, hsecond]
    ring
  refine ⟨hD, ?_⟩
  rw [hD]
  simpa only [hcov, hvar, u] using ac_weighted_cs p (fun b => g b-u) m hp

theorem affine_cell_dual_word {ι σ : Type*} [Fintype ι] [Fintype σ] [DecidableEq σ]
    (o : ι → Bool) (t : ι → Finset σ) :
    let L := fun y : Cube σ => ∑ i, sign (o i) * character (t i) y
    ∃ S : Finset ι, (∀ y : Cube σ, ∏ i ∈ S, character (t i) y = 1) ∧
      (Fintype.card ι : ℝ) - average (fun y => (L y - average L)^2) ≤ S.card := by
  classical
  let X (i : ι) (y : Cube σ) := sign (o i) * character (t i) y
  let L (y : Cube σ) := ∑ i, X i y
  let Good (s : Finset ι) : Prop :=
    (∀ y : Cube σ, ∏ i ∈ s, character (t i) y = 1) ∧
    ∃ c : ℝ, ∀ y : Cube σ, ∑ i ∈ s, X i y = c
  let V := Finset.univ.filter Good
  have hmem {s : Finset ι} : s ∈ V ↔ Good s := by simp [V]
  have hemp : (∅ : Finset ι) ∈ V := hmem.mpr ⟨by simp, 0, by simp⟩
  obtain ⟨S,hS,hmax⟩ := Finset.exists_max_image V Finset.card ⟨_,hemp⟩
  obtain ⟨hd,c,hsum⟩ := hmem.mp hS
  let R := Sᶜ
  have hfix {i : ι} (hi : i ∈ R) : t i ≠ ∅ := by
    intro he
    have hn : i ∉ S := by simpa [R] using hi
    have hG : Good (insert i S) := by
      refine ⟨?_, sign (o i) + c, ?_⟩
      · intro y
        rw [Finset.prod_insert hn, hd y, he] <;> simp [character]
      · intro y
        rw [Finset.sum_insert hn, hsum y] <;> simp [X, he, character]
    have h := hmax _ (hmem.mpr hG)
    rw [Finset.card_insert_of_notMem hn] at h
    omega
  have hsame {i j : ι} (hi : i ∈ R) (hj : j ∈ R) (ht : t i = t j) : o i = o j := by
    by_contra hn
    have hij : i ≠ j := fun e => hn (congrArg o e)
    have hjS : j ∉ S := by simpa [R] using hj
    have hiS : i ∉ S := by simpa [R] using hi
    have hi' : i ∉ insert j S := by simp [hij,hiS]
    have ho : sign (o i) = -sign (o j) := by
      cases a : o i <;> cases b : o j <;> simp_all [sign]
    have hG : Good (insert i (insert j S)) := by
      refine ⟨?_, c, ?_⟩
      · intro y
        simp only [Finset.prod_insert hi', Finset.prod_insert hjS, hd y, ht, mul_one,
          cut_char_self]
      · intro y
        simp only [Finset.sum_insert hi', Finset.sum_insert hjS, hsum y, X, ht, ho]
        ring
    have h := hmax _ (hmem.mpr hG)
    rw [Finset.card_insert_of_notMem hi', Finset.card_insert_of_notMem hjS] at h
    omega
  have hL (y : Cube σ) : L y = c + ∑ i ∈ R, X i y := by
    rw [← hsum y]
    exact (Finset.sum_add_sum_compl S (fun i => X i y)).symm
  have hz (i : ι) (hi : i ∈ R) : average (X i) = 0 := by
    have he : average (fun y : Cube σ => character (t i) y) = 0 := by
      simpa only [character, Finset.prod_empty, mul_one, if_neg (hfix hi)] using
        cut_orth (t i) (∅ : Finset σ)
    change average (fun y => sign (o i) * character (t i) y) = 0
    rw [cut_avg_scale, he, mul_zero]
  have hmean : average L = c := by
    have hr : average (fun y => ∑ i ∈ R, X i y) = 0 := by
      rw [cut_avg_sum]
      exact Finset.sum_eq_zero hz
    have hc : (Fintype.card (Cube σ) : ℝ) ≠ 0 := by positivity
    calc
      _ = average (fun y => c + ∑ i ∈ R, X i y) := congrArg average (funext hL)
      _ = average (fun _ : Cube σ => c) + average (fun y => ∑ i ∈ R, X i y) := by
        simp only [average, Finset.sum_add_distrib, mul_add]
      _ = c := by
        rw [hr, add_zero]
        simp only [average, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  have hcross {i j : ι} (hi : i ∈ R) (hj : j ∈ R) :
      average (fun y => X i y * X j y) = if t i = t j then 1 else 0 := by
    have pt (y : Cube σ) : X i y * X j y =
        (sign (o i) * sign (o j)) * (character (t i) y * character (t j) y) := by
      dsimp only [X]; ring
    simp_rw [pt]
    rw [cut_avg_scale,cut_orth]
    by_cases e : t i = t j
    · simp [e,hsame hi hj e,pack_sign_sq]
    · simp [e]
  have he (y : Cube σ) : (∑ i ∈ R, X i y)^2 = ∑ i ∈ R, ∑ j ∈ R, X i y * X j y := by
    rw [pow_two, Finset.sum_mul]
    simp only [Finset.mul_sum]
  have hge : (R.card : ℝ) ≤ average (fun y => (∑ i ∈ R, X i y)^2) := by
    simp_rw [he]
    rw [cut_avg_sum]
    calc
      (R.card : ℝ) = ∑ _i ∈ R, (1 : ℝ) := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i hi
        rw [cut_avg_sum]
        calc
          (1 : ℝ) = ∑ j ∈ R, (if i = j then (1 : ℝ) else 0) := by simp [hi]
          _ ≤ _ := by
            apply Finset.sum_le_sum
            intro j hj
            rw [hcross hi hj]
            by_cases h : i = j
            · subst j; simp
            · by_cases eq : t i = t j <;> simp [h,eq]
  have hV : average (fun y => (L y - average L)^2) =
      average (fun y => (∑ i ∈ R, X i y)^2) := by
    rw [hmean]
    simp_rw [hL]
    simp
  have hcard : (S.card : ℝ) + (R.card : ℝ) = Fintype.card ι := by
    simpa [R] using Finset.sum_add_sum_compl S (fun _ => (1 : ℝ))
  refine ⟨S,hd,?_⟩
  change (Fintype.card ι : ℝ) - average (fun y => (L y - average L)^2) ≤ S.card
  rw [hV]
  linarith only [hcard,hge]

private theorem ac_var_raw {α : Type*} [Fintype α] [Nonempty α] (a : α → ℝ) :
    average (fun y => (a y - average a)^2) =
      average (fun y => (a y)^2) - (average a)^2 := by
  have hc : (Fintype.card α : ℝ) ≠ 0 := by positivity
  have expand (c : ℝ) : average (fun y => (a y - c)^2) =
      average (fun y => (a y)^2) - (2*c)*average a + c^2 := by
    have pt (y : α) : (a y - c)^2 = (a y)^2 - (2*c)*a y + c^2 := by ring
    simp_rw [pt]
    simp only [average, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hc] <;> ring
  rw [expand]
  ring

theorem affine_cover_of_capped_duals {κ σ : Type*} [Fintype κ] [Fintype σ] [DecidableEq σ]
    (n d : ℕ) (f : Cube (Fin n) → ℝ) (g p : κ → ℝ) (q : κ → Cube (Fin n) → ℝ)
    (o : κ → Fin n → Bool) (t : κ → Fin n → Finset σ)
    (hg : IsBoolean g) (hp : ∀ b, 0 ≤ p b) (hq : ∀ b, ∑ x, q b x = 1)
    (hc : ∀ x, ∑ b, p b * q b x = (Fintype.card (Cube (Fin n)) : ℝ)⁻¹)
    (hm : ∀ b x, q b x ≠ 0 → f x = g b)
    (hchart : ∀ b (h : ℝ → ℝ), (∑ x, q b x * h (acL n x)) =
      average (fun y : Cube σ => h (∑ i, sign (o b i) * character (t b i) y)))
    (hcap : ∀ b (S : Finset (Fin n)), (∀ y : Cube σ, ∏ i ∈ S, character (t b i) y = 1) →
      S.card ≤ d) : singletonSum f ≤ Real.sqrt (d : ℝ) := by
  classical
  let m (b : κ) := ∑ x, q b x * acL n x
  let V (b : κ) := (∑ x, q b x * (acL n x)^2) - (m b)^2
  let D := ∑ b, p b * ((n : ℝ) - V b)
  obtain ⟨hpos,hcov⟩ := affine_cover_variance_bound n f g p q hg hp hq hc hm
  change D = ∑ b, p b * (m b)^2 at hpos
  change (singletonSum f)^2 ≤ (1 - (average f)^2) * D at hcov
  have hD0 : 0 ≤ D := by
    rw [hpos]
    exact Finset.sum_nonneg fun b _ => mul_nonneg (hp b) (sq_nonneg _)
  have hlocal (b : κ) : (n : ℝ) - V b ≤ d := by
    let a (y : Cube σ) := ∑ i, sign (o b i) * character (t b i) y
    have e₁ : m b = average a := hchart b (fun z => z)
    have e₂ : (∑ x, q b x * (acL n x)^2) = average (fun y => (a y)^2) :=
      hchart b (fun z => z^2)
    obtain ⟨S,hword,hdef⟩ := affine_cell_dual_word (o b) (t b)
    have hb : (n : ℝ) - average (fun y => (a y - average a)^2) ≤ S.card := by
      simpa only [Fintype.card_fin] using hdef
    rw [ac_var_raw] at hb
    change (n : ℝ) - ((∑ x, q b x * (acL n x)^2) - (m b)^2) ≤ d
    rw [e₁,e₂]
    exact hb.trans (by exact_mod_cast hcap b S hword)
  have hone : average (fun _ : Cube (Fin n) => (1 : ℝ)) = 1 := by simp [average]
  have hmass : ∑ b, p b = 1 := by
    simpa only [mul_one, hq, hone] using ac_disintegrate p q hc (fun _ => (1 : ℝ))
  have hup : D ≤ (d : ℝ) := calc
    _ ≤ ∑ b, p b * (d : ℝ) :=
      Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hlocal b) (hp b)
    _ = d := by rw [← Finset.sum_mul, hmass, one_mul]
  have hμ : 1 - (average f)^2 ≤ 1 := sub_le_self _ (sq_nonneg _)
  have hsq : (singletonSum f)^2 ≤ D := hcov.trans
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hμ hD0)
  calc
    singletonSum f ≤ |singletonSum f| := le_abs_self _
    _ = Real.sqrt ((singletonSum f)^2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ _ := Real.sqrt_le_sqrt (hsq.trans hup)

namespace WeightedShell

private theorem invF {n : ℕ} (f : Cube (Fin n) → ℝ) (x : Cube (Fin n)) :
    (∑ s : Finset (Fin n), fourierCoeff f s * character s x) = f x := by
  classical
  have K (y : Cube (Fin n)) :
      (∑ s : Finset (Fin n), character s y * character s x) =
        if y = x then (Fintype.card (Cube (Fin n)) : ℝ) else 0 := by
    have E : (∏ i : Fin n, (1 + sign (y i) * sign (x i))) =
        ∑ s ∈ (Finset.univ : Finset (Fin n)).powerset,
          ∏ i ∈ s, sign (y i) * sign (x i) := Finset.prod_one_add _
    have hu : (Finset.univ : Finset (Fin n)).powerset = Finset.univ := by ext; simp
    rw [hu] at E
    simp only [character, ← Finset.prod_mul_distrib]
    rw [← E]
    by_cases h : y = x
    · subst y
      norm_num [pack_sign_sq, Cube]
    · rw [if_neg h]
      obtain ⟨i, hi⟩ : ∃ i, y i ≠ x i := by
        by_contra! hh
        exact h (funext hh)
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      cases hy : y i <;> cases hx : x i <;> simp_all [sign]
  calc
    _ = (Fintype.card (Cube (Fin n)) : ℝ)⁻¹ *
        ∑ s : Finset (Fin n), ∑ y : Cube (Fin n),
          f y * (character s y * character s x) := by
      simp only [coeffAvg (inferInstance : Fintype (Cube (Fin n))), average,
        Finset.mul_sum, Finset.sum_mul, mul_assoc]
    _ = (Fintype.card (Cube (Fin n)) : ℝ)⁻¹ *
        ∑ y : Cube (Fin n), f y *
          (if y = x then (Fintype.card (Cube (Fin n)) : ℝ) else 0) := by
      rw [Finset.sum_comm]
      apply congrArg ((Fintype.card (Cube (Fin n)) : ℝ)⁻¹ * ·)
      exact Finset.sum_congr rfl fun y _ => by rw [← Finset.mul_sum, K]
    _ = f x := by simp [mul_ite, mul_left_comm]

private theorem posCorner {n : ℕ} (f : Cube (Fin n) → ℝ) (hf : IsBoolean f)
    (w : Cube (Fin n) → Fin n → ℝ) (hw : ∀ x i, 0 ≤ w x i ∧ w x i ≤ 1)
    (rev : ∀ x i, w (cutToggle i x) i = w x i)
    (c ε : ℝ) (hc : 0 ≤ c) (hε : 0 ≤ ε) (a : Fin n → ℝ)
    (he : ∀ y, c + ∑ j, a j * sign (y j) ≤
      f y - (∑ j, w y j * (f y - f (cutToggle j y))) / 2 + ε) :
    c + ∑ j, |a j| ≤ 1 + 3*ε := by
  classical
  let x : Cube (Fin n) := fun j => decide (a j < 0)
  let G (y : Cube (Fin n)) := c + ∑ j, a j * sign (y j)
  have leG (y) : G y ≤ f y - (∑ j, w y j * (f y - f (cutToggle j y))) / 2 + ε := he y
  have align (j) : a j * sign (x j) = |a j| := by
    by_cases h : a j < 0
    · simp [x, sign, h, abs_of_neg h]
    · simp [x, sign, h, abs_of_nonneg (le_of_not_gt h)]
  have peak : G x = c + ∑ j, |a j| := by simp only [G, align]
  have nn (y : Cube (Fin n)) (j : Fin n) :
      0 ≤ w y j * (1 - f (cutToggle j y)) := by
    apply mul_nonneg (hw y j).1
    rcases hf (cutToggle j y) with h | h <;> rw [h] <;> norm_num
  by_contra! bad
  have large : 1 + 3*ε < G x := by rwa [peak]
  have fx : f x = -1 := (hf x).resolve_right (by
    intro hx
    have H := leG x
    rw [hx] at H
    have hh := Finset.sum_nonneg (s := Finset.univ) (fun j _ => nn x j)
    linarith only [large, H, hh, hε])
  let v (i : Fin n) := (1 + f (cutToggle i x)) / 2
  have v0 (i) : 0 ≤ v i := by
    rcases hf (cutToggle i x) with h | h <;> norm_num [v, h]
  have count : 1 + G x - ε ≤ ∑ i, w x i * v i := by
    have pt (i) : w x i * (f x - f (cutToggle i x)) = -2 * (w x i * v i) := by
      rw [fx]
      dsimp only [v]
      ring
    have H := leG x
    simp_rw [pt] at H
    rw [← Finset.mul_sum, fx] at H
    linarith only [H]
  have many : 2 < ∑ i, v i := by
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      mul_le_mul_of_nonneg_right (hw x i).2 (v0 i))
    simp only [one_mul] at hh
    linarith only [hh, count, large, hε]
  have flipG (i : Fin n) : G (cutToggle i x) = G x - 2 * |a i| := by
    have pt (j) : a j * sign (cutToggle i x j) =
        a j * sign (x j) - (if i = j then 2 * |a i| else 0) := by
      rw [cut_toggle_sign]
      by_cases h : i = j
      · subst j
        simp [align] <;> nlinarith only [align i]
      · simp [h]
    simp only [G, pt, Finset.sum_sub_distrib]
    simp <;> ring
  have charge (i : Fin n) :
      v i * (G x - 1 - ε) + w x i * v i ≤ 2 * |a i| := by
    rcases hf (cutToggle i x) with hy | hy
    · have hv : v i = 0 := by simp [v, hy]
      rw [hv, zero_mul, mul_zero, add_zero]
      positivity
    · have hv : v i = 1 := by norm_num [v, hy]
      have back : cutToggle i (cutToggle i x) = x := (cutToggle i).left_inv x
      have hh : w (cutToggle i x) i * (1 - f (cutToggle i (cutToggle i x))) ≤
          ∑ j, w (cutToggle i x) j * (1 - f (cutToggle j (cutToggle i x))) :=
        Finset.single_le_sum (fun j _ => nn (cutToggle i x) j) (Finset.mem_univ i)
      rw [back, fx, rev] at hh
      have H := leG (cutToggle i x)
      rw [hy, flipG] at H
      rw [hv, one_mul, mul_one]
      linarith only [hh, H]
  have tot := Finset.sum_le_sum (s := Finset.univ) (fun i _ => charge i)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at tot
  have pos := mul_pos (sub_pos.mpr many) (show 0 < G x - 1 - ε by linarith only [large, hε])
  nlinarith only [tot, count, pos, peak, large, hc]

theorem edge_certificate_stable {n : ℕ} (f : Cube (Fin n) → ℝ) (hf : IsBoolean f)
    (w : Cube (Fin n) → Fin n → ℝ) (hw : ∀ x i, 0 ≤ w x i ∧ w x i ≤ 1)
    (rev : ∀ x i, w (cutToggle i x) i = w x i)
    (c : ℝ) (a : Fin n → ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    (he : ∀ y, |(c + ∑ j, a j * sign (y j)) -
      (f y - (∑ j, w y j * (f y - f (cutToggle j y))) / 2)| ≤ ε) :
    |c| + ∑ j, |a j| ≤ 1 + 3*ε := by
  by_cases hc : 0 ≤ c
  · rw [abs_of_nonneg hc]
    apply posCorner f hf w hw rev c ε hc hε a
    intro y
    linarith only [(abs_le.mp (he y)).2]
  · have hb : IsBoolean (fun x => -f x) := by
      intro x
      rcases hf x with h | h <;> simp [h]
    have hn (y : Cube (Fin n)) :
        -c + (∑ j, (-a j) * sign (y j)) ≤
        -f y - (∑ j, w y j * (-f y - (-f (cutToggle j y)))) / 2 + ε := by
      have pt (j : Fin n) : w y j * (-f y - (-f (cutToggle j y))) =
          -(w y j * (f y - f (cutToggle j y))) := by ring
      simp only [pt, neg_mul, Finset.sum_neg_distrib]
      linarith only [(abs_le.mp (he y)).1]
    have H := posCorner (fun x => -f x) hb w hw rev (-c) ε (by linarith) hε
      (fun i => -a i) hn
    simpa only [abs_neg, abs_of_neg (lt_of_not_ge hc)] using H

theorem edge_certificate {n : ℕ} (f : Cube (Fin n) → ℝ) (hf : IsBoolean f)
    (w : Cube (Fin n) → Fin n → ℝ) (hw : ∀ x i, 0 ≤ w x i ∧ w x i ≤ 1)
    (rev : ∀ x i, w (cutToggle i x) i = w x i)
    (c : ℝ) (a : Fin n → ℝ)
    (he : ∀ y, c + ∑ j, a j * sign (y j) =
      f y - (∑ j, w y j * (f y - f (cutToggle j y))) / 2) :
    |c| + ∑ j, |a j| ≤ 1 := by
  simpa using edge_certificate_stable f hf w hw rev c a 0 le_rfl
    (fun y => by simp [he y])

noncomputable def defect {n : ℕ} (f : Cube (Fin n) → ℝ) (w : Fin n → ℝ)
    (x : Cube (Fin n)) : ℝ :=
  ∑ s : Finset (Fin n), if 2 ≤ s.card then
    (1 - ∑ i ∈ s, w i) * (fourierCoeff f s * character s x) else 0

/-- Only the signed residual is charged, not the sum of absolute errors of
the individual nonlinear Fourier coefficients. -/
theorem spectral_defect_bound {n : ℕ} (f : Cube (Fin n) → ℝ) (hf : IsBoolean f)
    (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1)
    (ε : ℝ) (hε : 0 ≤ ε) (hdef : ∀ x, |defect f w x| ≤ ε) :
    |fourierCoeff f ∅| + ∑ i, (1 - w i) * |fourierCoeff f {i}| ≤ 1 + 3*ε := by
  classical
  let a (i : Fin n) := (1 - w i) * fourierCoeff f {i}
  have eqG (x : Cube (Fin n)) :
      f x - (∑ i, w i * (f x - f (cutToggle i x))) / 2 =
        (fourierCoeff f ∅ + ∑ i, a i * sign (x i)) + defect f w x := by
    have ch (s : Finset (Fin n)) :
        (∑ i, w i * (character s x - character s (cutToggle i x))) =
          2 * ((∑ i ∈ s, w i) * character s x) := by
      have pt (i : Fin n) : w i * (character s x - character s (cutToggle i x)) =
          if i ∈ s then (2 * character s x) * w i else 0 := by
        rw [cut_toggle_char]
        by_cases hi : i ∈ s <;> simp [hi] <;> ring
      simp_rw [pt]
      have filt : Finset.univ.filter (fun i => i ∈ s) = s := by ext; simp
      rw [← Finset.sum_filter, filt, ← Finset.mul_sum]
      ring
    have lap : (∑ i, w i * (f x - f (cutToggle i x))) / 2 =
        ∑ s : Finset (Fin n), (∑ i ∈ s, w i) * (fourierCoeff f s * character s x) := by
      have pt (i : Fin n) : w i * (f x - f (cutToggle i x)) =
          ∑ s : Finset (Fin n), fourierCoeff f s *
            (w i * (character s x - character s (cutToggle i x))) := by
        have h : f x - f (cutToggle i x) =
            ∑ s : Finset (Fin n), fourierCoeff f s *
              (character s x - character s (cutToggle i x)) := by
          simp only [mul_sub, Finset.sum_sub_distrib, invF]
        rw [h, Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ => by ring
      simp_rw [pt]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, ch]
      apply (div_eq_iff (by norm_num : (2 : ℝ) ≠ 0)).2
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun s _ => by ring
    let B (s : Finset (Fin n)) := (1 - ∑ i ∈ s, w i) * (fourierCoeff f s * character s x)
    let T (s : Finset (Fin n)) := (if s = ∅ then fourierCoeff f ∅ else 0) +
          ∑ i : Fin n, if s = {i} then a i * sign (x i) else 0
    have term (s : Finset (Fin n)) : B s = T s + (if 2 ≤ s.card then B s else 0) := by
      by_cases h0 : s = ∅
      · subst s; simp [T, B, character]
      by_cases h1 : s.card = 1
      · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
        simp [T, B, a, character, mul_assoc]
      have hn (i : Fin n) : s ≠ {i} := by rintro rfl; simp at h1
      have hp : 0 < s.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0)
      simp [T, h0, hn, show 2 ≤ s.card by omega]
    have sumT : (∑ s, T s) = fourierCoeff f ∅ + ∑ i, a i * sign (x i) := by
      unfold T
      rw [Finset.sum_add_distrib]
      congr 1
      · simp
      · rw [Finset.sum_comm]; simp
    calc
      _ = ∑ s, B s := by
        rw [lap, ← invF f x, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun s _ => by dsimp only [B]; ring
      _ = (∑ s, T s) + defect f w x := by
        exact (Finset.sum_congr rfl (fun s (_ : s ∈ (Finset.univ : Finset (Finset (Fin n)))) =>
          term s)).trans Finset.sum_add_distrib
      _ = _ := by rw [sumT]
  have sub (u v : ℝ) : u - (u + v) = -v := by ring
  have H := edge_certificate_stable f hf (fun _ i => w i) (fun _ i => hw i)
    (fun _ _ => rfl) (fourierCoeff f ∅) a ε hε (fun x => by
      simpa only [eqG x, sub, abs_neg] using hdef x)
  simpa only [a, abs_mul, abs_of_nonneg (sub_nonneg.mpr (hw _).2)] using H

theorem weighted_mass {n : ℕ} (f : Cube (Fin n) → ℝ) (hf : IsBoolean f)
    (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1)
    (hs : ∀ s : Finset (Fin n), 2 ≤ s.card → fourierCoeff f s ≠ 0 →
      ∑ i ∈ s, w i = 1) :
    |fourierCoeff f ∅| + ∑ i, (1 - w i) * |fourierCoeff f {i}| ≤ 1 := by
  classical
  have hd (x : Cube (Fin n)) : defect f w x = 0 := by
    unfold defect
    apply Finset.sum_eq_zero
    intro s _
    by_cases hc : 2 ≤ s.card
    · by_cases hz : fourierCoeff f s = 0
      · simp [hc, hz]
      · simp [hc, hs s hc hz]
    · simp [hc]
  simpa using spectral_defect_bound f hf w hw 0 le_rfl (fun x => by simp [hd x])

private theorem conditioned_box {n : ℕ} (f : Cube (Fin n) → ℝ) (hf : IsBoolean f)
    (H : Finset (Fin n)) (z : Cube (Fin n)) :
    -1 ≤ ∑ s ∈ H.powerset, fourierCoeff f s * character s z ∧
    (∑ s ∈ H.powerset, fourierCoeff f s * character s z) ≤ 1 := by
  classical
  let K (x : Cube (Fin n)) := ∏ i ∈ H, (1 + sign (z i) * sign (x i))
  have pos (x) : 0 ≤ K x := by
    apply Finset.prod_nonneg
    intro i _
    cases hz : z i <;> cases hx : x i <;> norm_num [sign]
  have expK (x) : K x = ∑ s ∈ H.powerset, character s z * character s x := by
    simp only [K, character, ← Finset.prod_mul_distrib]
    exact Finset.prod_one_add H
  have transF : average (fun x => K x * f x) =
      ∑ s ∈ H.powerset, fourierCoeff f s * character s z := by
    have pt (x) : K x * f x =
        ∑ s ∈ H.powerset, character s z * (f x * character s x) := by
      rw [expK, Finset.sum_mul]
      exact Finset.sum_congr rfl fun s _ => by ring
    simp_rw [pt]
    rw [cut_avg_sum]
    exact Finset.sum_congr rfl fun s _ => by
      rw [cut_avg_scale, coeffAvg (inferInstance : Fintype (Cube (Fin n)))]
      ring
  have meanCh (s : Finset (Fin n)) :
      average (character s) = if s = ∅ then 1 else 0 := by
    calc
      average (character s) =
          average (fun x : Cube (Fin n) => character s x * character ∅ x) := by
        apply congrArg average
        funext x
        rw [show character (∅ : Finset (Fin n)) x = 1 by simp [character], mul_one]
      _ = _ := cut_orth s ∅
  have mass : average K = 1 := by
    rw [show K = _ from funext expK, cut_avg_sum]
    simp only [cut_avg_scale, meanCh, mul_ite, mul_one, mul_zero]
    simp [character]
  have mono {u v : Cube (Fin n) → ℝ} (h : ∀ x, u x ≤ v x) :
      average u ≤ average v := by
    unfold average
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => h x) (by positivity)
  have hh (x) : -K x ≤ K x * f x ∧ K x * f x ≤ K x := by
    rcases hf x with h | h <;> rw [h] <;> constructor <;> nlinarith only [pos x]
  have low := mono fun x => (hh x).1
  have hi := mono fun x => (hh x).2
  have negK : average (fun x => -K x) = -average K := by simp [average]
  rw [negK, mass, transF] at low
  rw [mass, transF] at hi
  exact ⟨low, hi⟩

private theorem subtotal {n : ℕ} (f : Cube (Fin n) → ℝ) (hf : IsBoolean f)
    (H : Finset (Fin n))
    (cap : ∀ s ⊆ H, 3 ≤ s.card → fourierCoeff f s = 0) :
    ∑ i ∈ H, |fourierCoeff f {i}| ≤ 1 := by
  classical
  let z : Cube (Fin n) := fun i => decide (fourierCoeff f {i} < 0)
  let y : Cube (Fin n) := fun i => !(z i)
  have align (i) : fourierCoeff f {i} * sign (z i) = |fourierCoeff f {i}| := by
    by_cases h : fourierCoeff f {i} < 0
    · simp [z, sign, h, abs_of_neg h]
    · simp [z, sign, h, abs_of_nonneg (le_of_not_gt h)]
  have anti (s : Finset (Fin n)) :
      character s y = (-1 : ℝ)^s.card * character s z := by
    have pt (i) : sign (y i) = (-1 : ℝ) * sign (z i) := by
      cases h : z i <;> norm_num [y, sign, h]
    simp only [character, pt, Finset.prod_mul_distrib, Finset.prod_const]
  have diff (s : Finset (Fin n)) (hm : s ∈ H.powerset) :
      fourierCoeff f s * character s z - fourierCoeff f s * character s y =
        ∑ i ∈ H, if s = {i} then 2 * |fourierCoeff f {i}| else 0 := by
    rw [anti]
    by_cases h : s.card = 1
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h
      have hi : i ∈ H := Finset.mem_powerset.mp hm (Finset.mem_singleton_self i)
      simp [hi, character, align] <;> nlinarith only [align i]
    · have hn (i : Fin n) : s ≠ {i} := by rintro rfl; simp at h
      by_cases h3 : 3 ≤ s.card
      · simp [hn, cap s (Finset.mem_powerset.mp hm) h3]
      · have hc : s.card = 0 ∨ s.card = 2 := by omega
        rcases hc with hc | hc <;> norm_num [hn, hc]
  have eqn : (∑ s ∈ H.powerset, fourierCoeff f s * character s z) -
      (∑ s ∈ H.powerset, fourierCoeff f s * character s y) =
      2 * ∑ i ∈ H, |fourierCoeff f {i}| := by
    rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl diff, Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => by simp [hi]
  linarith only [(conditioned_box f hf H z).2, (conditioned_box f hf H y).1, eqn]

theorem fractional_shell_bound {n : ℕ} (f : Cube (Fin n) → ℝ) (hf : IsBoolean f)
    (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1)
    (hs : ∀ s : Finset (Fin n), 2 ≤ s.card → fourierCoeff f s ≠ 0 →
      ∑ i ∈ s, w i = 1) :
    |fourierCoeff f ∅| * (3/2) + (∑ i, |fourierCoeff f {i}|) ≤ 5/2 := by
  classical
  let H := Finset.univ.filter (fun i : Fin n => (1/3 : ℝ) < w i)
  let b (i : Fin n) := |fourierCoeff f {i}|
  have cap (s : Finset (Fin n)) (hsub : s ⊆ H) (h3 : 3 ≤ s.card) :
      fourierCoeff f s = 0 := by
    by_contra hne
    have he := hs s (by omega) hne
    have ne : s.Nonempty := Finset.card_pos.mp (by omega)
    have hlt : (∑ _i ∈ s, (1/3 : ℝ)) < ∑ i ∈ s, w i :=
      Finset.sum_lt_sum_of_nonempty ne fun i hi => (Finset.mem_filter.mp (hsub hi)).2
    have hc : (3 : ℝ) ≤ s.card := by exact_mod_cast h3
    rw [he, Finset.sum_const, nsmul_eq_mul] at hlt
    linarith only [hlt, hc]
  have heavy : ∑ i ∈ H, b i ≤ 1 := subtotal f hf H cap
  have light (i : Fin n) (hi : i ∈ Hᶜ) :
      (2/3 : ℝ) * b i ≤ (1-w i) * b i := by
    have hn : i ∉ H := Finset.mem_compl.mp hi
    have hle : w i ≤ 1/3 := by simpa [H] using hn
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  have hl := Finset.sum_le_sum (s := Hᶜ) fun i hi => light i hi
  rw [← Finset.mul_sum] at hl
  have hp : 0 ≤ ∑ i ∈ H, (1-w i) * b i := Finset.sum_nonneg fun i _ =>
    mul_nonneg (sub_nonneg.mpr (hw i).2) (abs_nonneg _)
  have hb := weighted_mass f hf w hw hs
  change |fourierCoeff f ∅| + ∑ i, (1-w i)*b i ≤ 1 at hb
  change |fourierCoeff f ∅| * (3/2) + (∑ i, b i) ≤ 5/2
  linarith only [hl, hp, hb, heavy, Finset.sum_add_sum_compl H b,
    Finset.sum_add_sum_compl H (fun i => (1-w i)*b i)]

end WeightedShell



end Problem
