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

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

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

private theorem q4_corner_bound {n : ℕ} (b c : Fin n → ℝ)
    (hc : ∀ i, 0 ≤ c i ∧ c i ≤ 1 ∧ c i ≤ 8*b i)
    (h : Cube (Fin n) → ℝ)
    (ht : ∀ x, h x = -1 ∨ h x = 0 ∨ h x = 1)
    (lap : ∀ x, h x = 1 → ∑ i, (1 - h (cutToggle i x)) =
      6 - 4 * ∑ i, b i * sign (x i)) :
    ∀ x, h x = 1 → ∑ i, (8*b i-c i)*sign (x i) ≤ 12 - ∑ i, c i := by
  classical
  let neg (x : Cube (Fin n)) := Finset.univ.filter (fun i => x i = true)
  let G (x : Cube (Fin n)) := ∑ i, (8*b i-c i)*sign (x i)
  have aux : ∀ k : ℕ, ∀ x : Cube (Fin n), (neg x).card = k →
      h x = 1 → G x ≤ 12 - ∑ i, c i := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro x hk hx
      by_cases hp : ∃ i, x i = true ∧ h (cutToggle i x) = 1
      · obtain ⟨i, hi, hh⟩ := hp
        have hset : neg (cutToggle i x) = (neg x).erase i := by
          ext j
          by_cases hj : i = j
          · subst j; simp [neg, cutToggle, hi]
          · simp [neg, cutToggle, hj, Ne.symm hj]
        have hlt : (neg (cutToggle i x)).card < k := by
          have hm : i ∈ neg x := by simp [neg, hi]
          have he := Finset.card_erase_add_one hm
          rw [hset]
          omega
        apply le_trans _ (ih _ hlt _ rfl hh)
        dsimp only [G]
        apply Finset.sum_le_sum
        intro j _
        by_cases hj : i = j
        · subst j
          simp [cutToggle, hi, sign] <;> linarith [(hc i).2.2]
        · simp [cutToggle, hj]
      · have localBound (i : Fin n) :
            c i * (1 - sign (x i)) ≤ 2 * (1 - h (cutToggle i x)) := by
          cases hi : x i with
          | false =>
            rcases ht (cutToggle i x) with he | he | he <;> norm_num [sign, he]
          | true =>
            have hn : h (cutToggle i x) ≠ 1 := fun he => hp ⟨i,hi,he⟩
            rcases ht (cutToggle i x) with he | he | he
            · norm_num [sign, he] <;> linarith [(hc i).2.1]
            · norm_num [sign, he] <;> linarith [(hc i).2.1]
            · exact (hn he).elim
        have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => localBound i)
        have hs' : (∑ i, c i) - (∑ i, c i * sign (x i)) ≤
            2 * (6 - 4 * ∑ i, b i * sign (x i)) := by
          rw [← lap x hx, Finset.mul_sum]
          simpa only [mul_sub, mul_one, Finset.sum_sub_distrib] using hs
        have he : G x = 8 * (∑ i, b i * sign (x i)) -
            ∑ i, c i * sign (x i) := by
          simp only [G, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
        rw [he]
        linarith only [hs']
  exact fun x hx => aux _ x rfl hx

private theorem q4_corr {n : ℕ} (v : Fin n → ℝ) (h : Cube (Fin n) → ℝ) :
    average (fun x => h x * ∑ i, v i * sign (x i)) =
      ∑ i, v i * fourierCoeff h {i} := by
  classical
  calc
    _ = average (fun x => ∑ i, v i * (h x * character {i} x)) := by
      apply congrArg average
      funext x
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [character, Finset.prod_singleton]
      ring
    _ = ∑ i, average (fun x => v i * (h x * character {i} x)) :=
      cut_avg_sum Finset.univ (fun i x => v i * (h x * character {i} x))
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [cut_avg_scale, coeffAvg (inferInstance : Fintype (Cube (Fin n)))]

private theorem q4_charge_bound {n : ℕ} (b c : Fin n → ℝ)
    (hc : ∀ i, 0 ≤ c i ∧ c i ≤ 1 ∧ c i ≤ 8*b i)
    (h : Cube (Fin n) → ℝ)
    (ht : ∀ x, h x = -1 ∨ h x = 0 ∨ h x = 1)
    (ho : ∀ x, h (fun i => !(x i)) = -h x)
    (hn : ∃ x, h x ≠ 0)
    (hb : ∀ i, fourierCoeff h {i} = b i)
    (lap : ∀ x, h x = 1 → ∑ i, (1 - h (cutToggle i x)) =
      6 - 4 * ∑ i, b i * sign (x i)) :
    ∑ i, c i ≤ 12 := by
  classical
  by_contra! hbig
  let G (x : Cube (Fin n)) := ∑ i, (8*b i-c i)*sign (x i)
  have hg (x : Cube (Fin n)) : G (fun i => !(x i)) = -G x := by
    dsimp only [G]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    cases he : x i <;> simp [sign]
  have negAt (x : Cube (Fin n)) (hx : h x ≠ 0) : h x * G x < 0 := by
    rcases ht x with he | he | he
    · have hp : h (fun i => !(x i)) = 1 := by rw [ho, he]; norm_num
      have hh := q4_corner_bound b c hc h ht lap _ hp
      change G (fun i => !(x i)) ≤ _ at hh
      rw [hg] at hh
      rw [he]
      linarith only [hh,hbig]
    · exact (hx he).elim
    · have hh := q4_corner_bound b c hc h ht lap _ he
      change G x ≤ _ at hh
      rw [he, one_mul]
      linarith only [hh,hbig]
  obtain ⟨x₀,h₀⟩ := hn
  have hsum : (∑ x, h x * G x) < 0 := by
    apply Finset.sum_neg'
    · intro x _
      by_cases hz : h x = 0
      · simp [hz]
      · exact (negAt x hz).le
    · exact ⟨x₀, Finset.mem_univ _, negAt _ h₀⟩
  have hneg : average (fun x => h x * G x) < 0 := by
    unfold average
    exact mul_neg_of_pos_of_neg (by positivity) hsum
  change average (fun x => h x * ∑ i, (8*b i-c i)*sign (x i)) < 0 at hneg
  rw [q4_corr] at hneg
  simp_rw [hb] at hneg
  exact hneg.not_ge (Finset.sum_nonneg fun i _ =>
    mul_nonneg (sub_nonneg.mpr (hc i).2.2) (by linarith [(hc i).1, (hc i).2.2]))

private theorem q4_kernel {n : ℕ} (x y : Cube (Fin n)) :
    (∑ s : Finset (Fin n), character s x * character s y) =
      if x = y then (Fintype.card (Cube (Fin n)) : ℝ) else 0 := by
  classical
  by_cases hxy : x = y
  · subst y
    simp [cut_char_self, Cube, Fintype.card_fun]
  rw [if_neg hxy]
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := by
    by_contra! hh
    exact hxy (funext hh)
  have hsg : sign (x i) * sign (y i) = -1 := by
    cases hx : x i <;> cases hy : y i <;> simp_all [sign]
  let τ (s : Finset (Fin n)) := if i ∈ s then s.erase i else insert i s
  have hinv (s : Finset (Fin n)) : τ (τ s) = s := by
    by_cases hs : i ∈ s
    · simp [τ,hs,Finset.insert_erase hs]
    · simp [τ,hs]
  let e : Finset (Fin n) ≃ Finset (Fin n) := ⟨τ,τ,hinv,hinv⟩
  let G (s : Finset (Fin n)) := character s x * character s y
  have ins (s : Finset (Fin n)) (hs : i ∉ s) : G (insert i s) = -G s := calc
    _ = (sign (x i) * sign (y i)) * G s := by
      dsimp only [G]
      rw [ch_ins hs x, ch_ins hs y]
      ring
    _ = _ := by rw [hsg]; ring
  have hn (s : Finset (Fin n)) : G (τ s) = -G s := by
    by_cases hs : i ∈ s
    · simp only [τ, if_pos hs]
      have h := ins _ (Finset.notMem_erase i s)
      rw [Finset.insert_erase hs] at h
      linarith only [h]
    · simpa only [τ, if_neg hs] using ins s hs
  have hh := e.sum_comp G
  change (∑ s, G (τ s)) = ∑ s, G s at hh
  simp_rw [hn, Finset.sum_neg_distrib] at hh
  change (∑ s, G s) = 0
  linarith only [hh]

private theorem q4_inverse {n : ℕ} (f : Cube (Fin n) → ℝ) (x : Cube (Fin n)) :
    (∑ s, fourierCoeff f s * character s x) = f x := by
  classical
  let N : ℝ := Fintype.card (Cube (Fin n))
  have hN : N ≠ 0 := by dsimp [N]; positivity
  have he (s : Finset (Fin n)) : fourierCoeff f s * character s x =
      N⁻¹ * ∑ y, f y * (character s y * character s x) := by
    rw [coeffAvg (inferInstance : Fintype (Cube (Fin n)))]
    simp only [average, N, mul_assoc, Finset.sum_mul]
  calc
    _ = N⁻¹ * ∑ s, ∑ y, f y * (character s y * character s x) := by
      simp only [he, Finset.mul_sum]
    _ = N⁻¹ * ∑ y, f y * (∑ s, character s y * character s x) := by
      congr 1
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = N⁻¹ * (f x * N) := by simp [q4_kernel,N,mul_ite]
    _ = _ := by field_simp [hN]

private theorem q4_coeff_expand {n : ℕ} (a : Finset (Fin n) → ℝ) (s : Finset (Fin n)) :
    fourierCoeff (fun x => ∑ t, a t * character t x) s = a s := by
  classical
  rw [coeffAvg (inferInstance : Fintype (Cube (Fin n)))]
  have he (x : Cube (Fin n)) : (∑ t, a t * character t x) * character s x =
      ∑ t, a t * (character t x * character s x) := by
    rw [Finset.sum_mul]
    simp only [mul_assoc]
  simp_rw [he]
  rw [cut_avg_sum Finset.univ (fun t x => a t * (character t x * character s x))]
  simp_rw [cut_avg_scale, cut_orth]
  simp [mul_ite]

private theorem q4_char_neg {n : ℕ} (s : Finset (Fin n)) (x : Cube (Fin n)) :
    character s (fun i => !(x i)) = (-1 : ℝ)^s.card * character s x := by
  have hn (i : Fin n) : sign (!(x i)) = (-1 : ℝ)*sign (x i) := by
    cases e : x i <;> norm_num [sign]
  simp only [character, hn, Finset.prod_mul_distrib, Finset.prod_const]

private theorem q4_level1 {n : ℕ} (g : Finset (Fin n) → ℝ) :
    (∑ s, if s.card = 1 then g s else 0) = ∑ i, g {i} := by
  classical
  have he (s : Finset (Fin n)) : (if s.card = 1 then g s else 0) =
      ∑ i : Fin n, if s = {i} then g {i} else 0 := by
    by_cases hs : s.card = 1
    · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp hs
      simp
    · have hn (i : Fin n) : s ≠ {i} := by rintro rfl; simp at hs
      simp [hs,hn]
  simp_rw [he]
  rw [Finset.sum_comm]
  simp

private theorem q4_quartic_data {n : ℕ} (f : Cube (Fin n) → ℝ) (hf : IsBoolean f)
    (hd : fourierDegree f ≤ 4) :
    ∃ h : Cube (Fin n) → ℝ,
      (∀ x, h x = -1 ∨ h x = 0 ∨ h x = 1) ∧
      (∀ x, h (fun i => !(x i)) = -h x) ∧
      (∀ i, fourierCoeff h {i} = fourierCoeff f {i}) ∧
      ∀ x, (∑ i, (h x - h (cutToggle i x))) =
        6*h x - 4 * ∑ i, fourierCoeff f {i} * sign (x i) := by
  classical
  let a (s : Finset (Fin n)) :=
    if s.card = 1 ∨ s.card = 3 then fourierCoeff f s else 0
  let h (x : Cube (Fin n)) := ∑ s, a s * character s x
  have hodd (x : Cube (Fin n)) : h x = (f x - f (fun i => !(x i))) / 2 := by
    calc
      _ = ∑ s : Finset (Fin n), (fourierCoeff f s * character s x -
            fourierCoeff f s * character s (fun i => !(x i))) / 2 := by
        apply Finset.sum_congr rfl
        intro s _
        rw [q4_char_neg]
        by_cases hs : s.card ≤ 4
        · have cases' : s.card=0 ∨ s.card=1 ∨ s.card=2 ∨ s.card=3 ∨ s.card=4 := by omega
          rcases cases' with hh|hh|hh|hh|hh <;> norm_num [a,hh] <;> ring
        · have hz : fourierCoeff f s = 0 := by
            by_contra hn
            have hh : s.card ≤ fourierDegree f :=
              Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)
            omega
          simp [a,hz]
      _ = _ := by rw [← Finset.sum_div, Finset.sum_sub_distrib, q4_inverse, q4_inverse]
  refine ⟨h,?_,?_,?_,?_⟩
  · intro x
    rw [hodd]
    rcases hf x with hx|hx <;> rcases hf (fun i => !(x i)) with hy|hy <;> norm_num [hx,hy]
  · intro x
    rw [hodd (fun i => !(x i)), hodd x]
    simp only [Bool.not_not]
    ring
  · intro i
    calc
      _ = a {i} := q4_coeff_expand a _
      _ = _ := by simp [a]
  · intro x
    have he (s : Finset (Fin n)) : 2 * (s.card : ℝ) * (a s * character s x) =
        6 * (a s * character s x) -
          4 * (if s.card=1 then a s * character s x else 0) := by
      by_cases h₁ : s.card=1 <;> by_cases h₃ : s.card=3 <;> simp [a,h₁,h₃] <;> ring
    calc
      _ = ∑ s, 2 * (s.card : ℝ) * (a s * character s x) := by
        dsimp only [h]
        simp_rw [← Finset.sum_sub_distrib]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro s _
        calc
          _ = a s * ∑ i, (character s x - character s (cutToggle i x)) := by
            simp only [Finset.mul_sum, mul_sub]
          _ = _ := by rw [q4_char_laplacian]; ring
      _ = 6*h x - 4 * ∑ i, a {i} * character {i} x := by
        simp only [he, Finset.sum_sub_distrib, ← Finset.mul_sum, q4_level1, h]
      _ = _ := by simp [a,character]

-- The full Laplacian identity also supplies the singleton grid, without
-- a separate theorem on granularity of integer-valued polynomials.
private theorem q4_grid {n : ℕ} (h : Cube (Fin n) → ℝ) (b : Fin n → ℝ)
    (ht : ∀ x, h x = -1 ∨ h x = 0 ∨ h x = 1)
    (lap : ∀ x, (∑ i, (h x - h (cutToggle i x))) =
      6*h x - 4 * ∑ i, b i * sign (x i)) (i : Fin n) :
    ∃ z : ℤ, (z : ℝ) = 8*b i := by
  classical
  let v (x : Cube (Fin n)) : ℤ := if h x = 1 then 1 else if h x = 0 then 0 else -1
  have hv (x) : (v x : ℝ) = h x := by
    rcases ht x with hx|hx|hx <;> norm_num [v,hx]
  let M (x : Cube (Fin n)) : ℤ := 6*v x - ∑ j, (v x - v (cutToggle j x))
  let L (x : Cube (Fin n)) := ∑ j, b j * sign (x j)
  have hm (x) : (M x : ℝ) = 4*L x := by
    simp only [M,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_sum,hv,L]
    linarith only [lap x]
  let x₀ : Cube (Fin n) := fun _ => false
  have diff : L x₀ - L (cutToggle i x₀) = 2*b i := by
    dsimp only [L]
    rw [← Finset.sum_sub_distrib]
    calc
      _ = ∑ j : Fin n, if j=i then 2*b i else 0 := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : j=i
        · subst j; simp [x₀,cutToggle,sign] <;> ring
        · simp [x₀,cutToggle,sign,hj,Ne.symm hj]
      _ = _ := by simp
  refine ⟨M x₀ - M (cutToggle i x₀),?_⟩
  rw [Int.cast_sub, hm, hm]
  linarith only [diff]

private theorem q4_aligned_count {n : ℕ} (f : Cube (Fin n) → ℝ) (hf : IsBoolean f)
    (hd : fourierDegree f ≤ 4) (ha : ∀ i : Fin n, 0 ≤ fourierCoeff f {i}) :
    (Finset.univ.filter (fun i : Fin n => fourierCoeff f {i} ≠ 0)).card ≤ 12 := by
  classical
  obtain ⟨h,ht,ho,hb,lap⟩ := q4_quartic_data f hf hd
  let U := Finset.univ.filter (fun i : Fin n => fourierCoeff f {i} ≠ 0)
  change U.card ≤ 12
  by_contra hn
  obtain ⟨i,hi⟩ : U.Nonempty := Finset.card_pos.mp (by omega)
  have hne := (Finset.mem_filter.mp (show i ∈ Finset.univ.filter
    (fun j : Fin n => fourierCoeff f {j} ≠ 0) from hi)).2
  have hnz : ∃ x, h x ≠ 0 := by
    by_contra! he
    apply hne
    rw [← hb i, coeffAvg (inferInstance : Fintype (Cube (Fin n)))]
    simp [average,he]
  let c (j : Fin n) : ℝ := if j ∈ U then 1 else 0
  have hc (j) : 0 ≤ c j ∧ c j ≤ 1 ∧ c j ≤ 8*fourierCoeff f {j} := by
    by_cases hj : j ∈ U
    · have hnj := (Finset.mem_filter.mp (show j ∈ Finset.univ.filter
          (fun k : Fin n => fourierCoeff f {k} ≠ 0) from hj)).2
      have hp := lt_of_le_of_ne (ha j) (Ne.symm hnj)
      obtain ⟨z,hz⟩ := q4_grid h _ ht lap j
      have hpz : (0:ℝ) < (z:ℝ) := by rw [hz]; linarith only [hp]
      have hzi : (0:ℤ) < z := by exact_mod_cast hpz
      have hr : (1:ℝ) ≤ (z:ℝ) := by exact_mod_cast (show (1:ℤ) ≤ z by omega)
      simpa [c,hj,hz] using (show (0:ℝ) ≤ 1 ∧ (1:ℝ) ≤ 1 ∧ 1 ≤ (z:ℝ) from
        ⟨zero_le_one,le_rfl,hr⟩)
    · simp [c,hj,ha j]
  have H := q4_charge_bound _ c hc h ht ho hnz hb (fun x hx => by simpa [hx] using lap x)
  have H' : (U.card : ℝ) ≤ 12 := by simpa [c] using H
  exact hn (by exact_mod_cast H')



end Problem
