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

namespace EightWeight

def zchar {ι : Type*} (s : Finset ι) (x : Cube ι) : ℤ :=
  ∏ i ∈ s, TileResynthesis.sgn (x i)

def layer {ι : Type*} (G : Finset ι) (p : ℕ) (x : Cube ι) : ℤ :=
  ∑ s ∈ G.powersetCard p, zchar s x

abbrev Profile := ℕ × ℕ × ℕ

def row {ι : Type*} (A B C : Finset ι) (p : Profile) (x : Cube ι) : ℤ :=
  layer A p.1 x * layer B p.2.1 x * layer C p.2.2 x

def cost (p : Profile) := p.1 + 4*p.2.1 + 9*p.2.2

def linear {ι : Type*} [Fintype ι] (w : ι → ℕ) (x : Cube ι) : ℤ :=
  ∑ i, (w i : ℤ) * zchar {i} x

def residual {ι : Type*} [Fintype ι] (w : ι → ℕ) (A B C : Finset ι)
    (Q : Finset (Profile × ℤ)) (m : ℤ) (x : Cube ι) : ℤ :=
  m * linear w x - ∑ q ∈ Q, q.2 * row A B C q.1 x

noncomputable def pair {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Cube ι → ℝ) (g : Cube ι → ℤ) : ℝ :=
  average fun x => f x * (g x : ℝ)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem pair_sum {β : Type*} (f : Cube ι → ℝ) (U : Finset β)
    (g : β → Cube ι → ℤ) :
    pair f (fun x => ∑ s ∈ U, g s x) = ∑ s ∈ U, pair f (g s) := by
  unfold pair
  simp only [Int.cast_sum, Finset.mul_sum]
  exact cut_avg_sum U _

theorem pair_scale (f : Cube ι → ℝ) (a : ℤ) (g : Cube ι → ℤ) :
    pair f (fun x => a * g x) = (a : ℝ) * pair f g := by
  unfold pair
  simp only [Int.cast_mul, mul_left_comm (f _) (a : ℝ)]
  exact cut_avg_scale _ _

theorem pair_sub (f : Cube ι → ℝ) (g h : Cube ι → ℤ) :
    pair f (fun x => g x - h x) = pair f g - pair f h := by
  simp only [pair, average, Int.cast_sub, mul_sub, Finset.sum_sub_distrib]

theorem pair_char (f : Cube ι → ℝ) (s : Finset ι) :
    pair f (zchar s) = fourierCoeff f s := by
  have hz (b : Bool) : (TileResynthesis.sgn b : ℝ) = sign b := by
    cases b <;> norm_num [TileResynthesis.sgn, sign]
  rw [coeffAvg (inferInstance : Fintype (Cube ι))]
  simp only [pair, zchar, Int.cast_prod, hz, character]

theorem pair_row_zero (w : ι → ℕ) (A B C : Finset ι)
    (hab : Disjoint A B) (hac : Disjoint A C) (hbc : Disjoint B C)
    (ha : ∀ i ∈ A, w i = 1) (hb : ∀ i ∈ B, w i = 2) (hc : ∀ i ∈ C, w i = 3)
    (f : Cube ι → ℝ) (D : ℕ)
    (hcap : ∀ s : Finset ι, D < ∑ i ∈ s, w i ^ 2 → fourierCoeff f s = 0)
    (p : Profile) (hp : D < cost p) : pair f (row A B C p) = 0 := by
  have expand : row A B C p = fun x =>
      ∑ u ∈ C.powersetCard p.2.2, ∑ t ∈ B.powersetCard p.2.1,
        ∑ s ∈ A.powersetCard p.1, zchar s x * zchar t x * zchar u x := by
    funext x
    simp only [row, layer, Finset.sum_mul, Finset.mul_sum]
  rw [expand, pair_sum]
  apply Finset.sum_eq_zero
  intro u hu
  rw [pair_sum]
  apply Finset.sum_eq_zero
  intro t ht
  rw [pair_sum]
  apply Finset.sum_eq_zero
  intro s hs
  obtain ⟨hsA, hsc⟩ := Finset.mem_powersetCard.mp hs
  obtain ⟨htB, htc⟩ := Finset.mem_powersetCard.mp ht
  obtain ⟨huC, huc⟩ := Finset.mem_powersetCard.mp hu
  have hst : Disjoint s t := hab.mono hsA htB
  have hstu : Disjoint (s ∪ t) u :=
    Finset.disjoint_union_left.mpr ⟨hac.mono hsA huC, hbc.mono htB huC⟩
  have zU {v y : Finset ι} (h : Disjoint v y) (x : Cube ι) :
      zchar v x * zchar y x = zchar (v ∪ y) x := by
    simp only [zchar, Finset.prod_union h]
  simp_rw [zU hst, zU hstu]
  rw [pair_char]
  apply hcap
  have hsum (V : Finset ι) (m : ℕ) (hm : ∀ i ∈ V, w i = m) :
      (∑ i ∈ V, w i ^ 2) = V.card * m^2 := by
    calc
      _ = ∑ _i ∈ V, m^2 := Finset.sum_congr rfl fun i hi => by rw [hm i hi]
      _ = _ := by simp
  rw [Finset.sum_union hstu, Finset.sum_union hst,
    hsum s 1 (fun i hi => ha i (hsA hi)), hsum t 2 (fun i hi => hb i (htB hi)),
    hsum u 3 (fun i hi => hc i (huC hi)), hsc, htc, huc]
  simpa [cost, Nat.mul_comm] using hp

theorem certificate (w : ι → ℕ) (A B C : Finset ι)
    (hab : Disjoint A B) (hac : Disjoint A C) (hbc : Disjoint B C)
    (ha : ∀ i ∈ A, w i = 1) (hb : ∀ i ∈ B, w i = 2) (hc : ∀ i ∈ C, w i = 3)
    (D : ℕ) (Q : Finset (Profile × ℤ)) (m : ℤ) (hm : 0 < m)
    (hq : ∀ q ∈ Q, D < cost q.1)
    (hnum : (∑ x, |residual w A B C Q m x|)^2 ≤
      ((Fintype.card (Cube ι) : ℤ)*m)^2 * (D : ℤ))
    (f : Cube ι → ℝ) (hf : ∀ x, |f x| ≤ 1)
    (hcap : ∀ s : Finset ι, D < ∑ i ∈ s, w i ^ 2 → fourierCoeff f s = 0) :
    (∑ i, (w i : ℝ) * fourierCoeff f {i}) ≤ Real.sqrt D := by
  let R := residual w A B C Q m
  let N := Fintype.card (Cube ι)
  let G := ∑ x, |R x|
  have hN : 0 < (N : ℝ) := by dsimp [N]; positivity
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hlin : pair f (linear w) = ∑ i, (w i : ℝ) * fourierCoeff f {i} := by
    unfold linear
    rw [pair_sum]
    simp only [pair_scale, pair_char, Int.cast_natCast]
  have hid : pair f R = (m : ℝ) * ∑ i, (w i : ℝ) * fourierCoeff f {i} := by
    change pair f (fun x => m * linear w x - ∑ q ∈ Q, q.2 * row A B C q.1 x) = _
    rw [pair_sub, pair_scale, hlin, pair_sum]
    have hz : (∑ q ∈ Q, pair f (fun x => q.2 * row A B C q.1 x)) = 0 := by
      apply Finset.sum_eq_zero
      intro q hq'
      rw [pair_scale, pair_row_zero w A B C hab hac hbc ha hb hc f D hcap q.1 (hq q hq'),
        mul_zero]
    rw [hz, sub_zero]
  have hu : pair f R ≤ (N : ℝ)⁻¹ * (G : ℝ) := by
    unfold pair average
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hN.le)
    simp only [G, Int.cast_sum, Int.cast_abs]
    apply Finset.sum_le_sum
    intro x _
    calc
      f x * (R x : ℝ) ≤ |f x * (R x : ℝ)| := le_abs_self _
      _ ≤ |(R x : ℝ)| := by
        rw [abs_mul]
        simpa using mul_le_mul_of_nonneg_right (hf x) (abs_nonneg (R x : ℝ))
  have hs : (G : ℝ)^2 ≤ ((N : ℝ)*(m : ℝ))^2*(D : ℝ) := by
    change G^2 ≤ ((N : ℤ)*m)^2 * (D : ℤ) at hnum
    exact_mod_cast hnum
  have hg : (G : ℝ) ≤ (N : ℝ)*(m : ℝ)*Real.sqrt D := by
    by_contra! h
    have hh := mul_self_lt_mul_self (show 0 ≤ (N : ℝ)*(m : ℝ)*Real.sqrt D by positivity) h
    have he : ((N : ℝ)*(m : ℝ)*Real.sqrt D)^2 = ((N : ℝ)*(m : ℝ))^2*(D : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    nlinarith only [hs, hh, he]
  apply (mul_le_mul_iff_of_pos_left hm').mp
  calc
    _ = pair f R := hid.symm
    _ ≤ _ := hu
    _ ≤ (N : ℝ)⁻¹ * ((N : ℝ)*(m : ℝ)*Real.sqrt D) :=
      mul_le_mul_of_nonneg_left hg (inv_nonneg.mpr hN.le)
    _ = _ := by field_simp

def wgt8 (a b : ℕ) (i : Fin 8) : ℕ :=
  if i.val < 8 - (a+b) then 3 else if i.val < 8-a then 2 else 1

def grp8 (a b k : ℕ) : Finset (Fin 8) := Finset.univ.filter (fun i => wgt8 a b i = k)

theorem grp_mem (a b k : ℕ) (i : Fin 8) (h : i ∈ grp8 a b k) : wgt8 a b i = k :=
  (Finset.mem_filter.mp h).2

theorem grp_dis (a b k l : ℕ) (h : k ≠ l) : Disjoint (grp8 a b k) (grp8 a b l) := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  exact h ((grp_mem a b k i hi).symm.trans (grp_mem a b l i hj))

def lo8 (r : ℕ) := r % 64
def hi8 (r : ℕ) := (r / 64) % 64
def m8 (r : ℕ) : ℤ := ((r / 4096) % 4096 : ℕ)

def item8 (r t : ℕ) : Profile × ℤ :=
  let v := (r >>> (32 + 24*t)) % 16777216
  let z : ℤ := (v / 1024 : ℕ)
  ((v % 8, (v / 8) % 8, (v / 64) % 8), if (v / 512) % 2 = 1 then -z else z)

def q8 (r : ℕ) : Finset (Profile × ℤ) :=
  (Finset.range ((r >>> 24) % 256)).image (item8 r)

def tab8 : ℕ → ℕ → Finset ℕ
  | 1, 1 => {0x408000c40020010c1, 0xc4001001204, 0x781000701000681000b88000b08000a88000f40000ec008001489, 0x4c90005010021880015080016c005004693, 0xf49000f81000908001540040039db, 0x1fe8}
  | 1, 2 => {0x808000c40020010c1, 0x611000c4002001204, 0x701000681000b50000ad0000a50000b08000a88000f40000ec009001409, 0xb11000691000901000a88000ec005002551, 0x4910004d00013400012c004002696, 0x508000940020019db, 0x1fe8}
  | 1, 3 => {0x808000c40020010c1, 0x611000a18000c4003001204, 0x4d90004590006c9000649000b01000a81000ad0000a50001308001288001ac00b002349, 0x1ed0001e50003f08003a880056c00500840e, 0x891000898001b08001688002ec005004551, 0x6d90004c90009010008d0001108050027d6, 0x71801001be0, 0x1ff0}
  | 1, 4 => {0x808000c40020010c1, 0x621000611000a18000c4004001204, 0x8a10008210004d90004590006c9000649000a810008e0000860000ad0000a50001288001ac00d002349, 0x6810006d0000650000a88000ec00500140e, 0x8590008910008c9000c60002e88004ac006008551, 0xaa10006d90004c9000ae00008d0050027d6, 0x1fe0}
  | 1, 5 => {0x808000c40020010c1, 0x621000611000a28000a18000c4005001204, 0xc690008a1000821000459000649000a810010a8001028000860000a500012880b002349, 0x2269002281000828001650003a880500840e, 0xa69000491000860000498000a8805002551, 0x6a1000aa802001896, 0x1fe3}
  | 1, 6 => {0x808000c40020010c1, 0x631000621000611000a28000a18000c4006001204, 0xc69001021000c59001649001870001028001a18003a500800c2c9, 0x1421001459005470005428002460003a500601040c, 0x66900067000046003002611, 0x1fd9}
  | 2, 1 => {0x808000c40020010c1, 0xc4001001204, 0x7490006c9000649000b01000a81001308001288001b40001ac009002349, 0x110a00088a0011420008c20015490008c9000901000e88000f40001ac00a00354e, 0x70a000742000749000501000d0800154006002916, 0x1fe5}
  | 2, 2 => {0x808000c40020010c1, 0x611000c4002001204, 0x6c9000649000b01000a81000ad0000a50001308001288001ac009002349, 0x452000681000b08000e880016c00500248e, 0x9110008910004c90008d00012c005002693, 0x508010019db, 0x1fe8}
  | 2, 3 => {0x808000c40020010c1, 0x611000a18000c4003001204, 0x4d90004590006c9000649000a81000ad0000a50001288001ac009002349, 0x6810006d0000650000a88000ec00500140e, 0x4d200088a000cc20004910008c90004d0001288001ac008003551, 0x6d90004d002001896, 0x1fe3}
  | 2, 4 => {0x808000c40020010c1, 0x621000611000a18000c4004001204, 0x8a1000821000459000649000a81000860000a5000128808002349, 0x821000459000860000a500012880500240e, 0x88a0006a1000491000c6000128805003551, 0x6a101001896, 0x1fe3}
  | 2, 5 => {0x808000c40020010c1, 0x621000611000a28000a18000c4005001204, 0xc69000821000459000649001028000860000a5007002349, 0x821000c59001028001a500400840e, 0x66900046002001611, 0x1fd9}
  | 3, 1 => {0x603000808000c4003001081, 0x408000c40020010c3, 0x60a00184002002144, 0xc4001001206, 0xac9000a49000f01000e81001b08001a880026c007003349, 0x9030008830004c20013080012880016c00600250e, 0x4c9000901001108030027d5, 0x1fe0}
  | 3, 2 => {0x603000808000c4003001081, 0x808000c40020010c3, 0x60a000a1100184003002144, 0x611000c4002001206, 0x4930004130004cb00044b0006c2000642000681000ad0000a50000a88000ec00b001289, 0x4d2000452000a81000ed0000e50001288001ac00700240b, 0xa930016cb00108a003891002cc90070d00052c0070105d1, 0x8d001001898, 0x1fe3}
  | 3, 3 => {0x603000808000c4003001081, 0x808000c40020010c3, 0x61a00060a000a1100121800184005002144, 0x611000a18000c4003001206, 0x49300041300044b00069a00061a000642000659000681000e98000e18000a50000a880c001289, 0x45b00084b000452000c59001281000e50002288070043cb, 0x859000c91001098000a8804003550, 0x1fd6}
  | 3, 4 => {0x603000808000c4003001081, 0x808000840020010c3, 0x61a00060a000a21000a1100121800184006002144, 0x621000611000a18000c4004001206, 0x42300045b00041300044b000642000a60000a18000a5008001289, 0xa2300045b00084b000452000821000c59001060000e50080043cb, 0x45900086002002550, 0x1fd6}
  | 4, 1 => {0x603000808000c4003001081, 0x808000c40020010c3, 0x60a00184002002144, 0xc4001001206, 0x12c40012440004cb00044b000ec9000e490012810022880032c009004309, 0x681000a88000ec00300148d, 0x4c90006c002001693, 0x1fdb}
  | 4, 2 => {0x603000808000c4003001081, 0x808000c40020010c3, 0x60a000a1100184003002144, 0x611000c4002001206, 0x654000642000649000a81000e5000128806002289, 0xc4b000852001a81001a50003288050063cb, 0x49100068802001550, 0x1fd6}
  | 4, 3 => {0x603000808000c4003001081, 0x808000c40020010c3, 0x61a00060a000a1100121800184005002144, 0x611000a18000c4003001206, 0x81a000452000642000c59000e49001a5006006289, 0x45400045b00084b000452000c59000e50060043cb, 0x65b010025d0, 0x1fd8}
  | 5, 1 => {0x605000603000808000c4004001081, 0x405000808000c40030010c3, 0x60a00184002002144, 0x40c001840020021c6, 0x84001001208, 0x642000a49000a8100128804002289, 0x84d00044b000a81001288040023cb, 0xa8c001c8a020145d0, 0x1fd8}
  | 5, 2 => {0x605000603000808000c4004001081, 0x405000808000c40030010c3, 0x60a000a1100184003002144, 0x40c000a11001840030021c6, 0x611000c4002001208, 0xa1500064d000654000642000649000e5006002289, 0x649000a500200234b, 0x4520100348e, 0x1fd3}
  | 6, 1 => {0x605000603000808000c4004001081, 0x405000808000c40030010c3, 0x60e00060a00184003002144, 0x40c001840020021c6, 0xc4001001208, 0x642000a4902003289, 0x6490100234b, 0x1fce}
  | _, _ => ∅

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem all_num : ∀ a b : Fin 7, ∀ r ∈ tab8 a b,
    0 < m8 r ∧ (∀ q ∈ q8 r, hi8 r < cost q.1) ∧
    (∑ x, |residual (wgt8 a b) (grp8 a b 1) (grp8 a b 2) (grp8 a b 3)
      (q8 r) (m8 r) x|)^2 ≤
      ((Fintype.card (Cube (Fin 8)) : ℤ)*m8 r)^2 * (lo8 r : ℤ) := by
  decide

theorem all_cover : ∀ a b : Fin 7, 0 < a.val → 0 < b.val → a.val+b.val < 8 →
    ∀ t : Fin 64, 0 < t.val → ∃ r ∈ tab8 a b,
      lo8 r ≤ t.val ∧ t.val ≤ hi8 r ∧ (t.val = 63 → q8 r = ∅) := by
  decide

theorem all_profiles (a b : Fin 7) (ha : 0 < a.val) (hb : 0 < b.val)
    (hab : a.val+b.val < 8) (D : ℕ) (f : Cube (Fin 8) → ℝ) (hf : ∀ x, |f x| ≤ 1)
    (hcap : ∀ s : Finset (Fin 8), D < ∑ i ∈ s, wgt8 a b i ^ 2 → fourierCoeff f s = 0) :
    (∑ i, (wgt8 a b i : ℝ) * fourierCoeff f {i}) ≤ Real.sqrt D := by
  by_cases h0 : D = 0
  · subst D
    have hw : ∀ a b : Fin 7, ∀ i : Fin 8, 0 < wgt8 a b i ^ 2 := by decide
    have hz (i : Fin 8) : fourierCoeff f {i} = 0 := hcap {i} (by simpa using hw a b i)
    simp [hz]
  let t : Fin 64 := ⟨min D 63, by omega⟩
  have ht0 : 0 < t.val := by change 0 < min D 63; omega
  obtain ⟨r, hr, hlo, hhi, hend⟩ := all_cover a b ha hb hab t ht0
  obtain ⟨hm, hq, hn⟩ := all_num a b r hr
  have hld : lo8 r ≤ D := hlo.trans (min_le_left D 63)
  apply certificate (wgt8 a b) (grp8 a b 1) (grp8 a b 2) (grp8 a b 3)
    (grp_dis a b 1 2 (by decide)) (grp_dis a b 1 3 (by decide))
    (grp_dis a b 2 3 (by decide)) (grp_mem a b 1) (grp_mem a b 2) (grp_mem a b 3)
    D (q8 r) (m8 r) hm ?_ ?_ f hf hcap
  · intro q h
    by_cases hD : D ≤ 63
    · have he : t.val = D := min_eq_left hD
      exact lt_of_le_of_lt (he ▸ hhi) (hq q h)
    · have he : t.val = 63 := min_eq_right (by omega)
      simp [hend he] at h
  · exact hn.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hld) (sq_nonneg _))

end EightWeight



end Problem
