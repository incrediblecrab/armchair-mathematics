```lean
namespace EightFold

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

noncomputable def obj {ι : Type*} [Fintype ι] (w : ι → ℝ) (f : Cube ι → ℝ) : ℝ :=
  ∑ a, w a * fourierCoeff f {a}

def Cap {ι : Type*} [Fintype ι] (w : ι → ℝ) (f : Cube ι → ℝ) (D : ℝ) : Prop :=
  ∀ S, fourierCoeff f S ≠ 0 → (∑ a ∈ S, w a ^ 2) ≤ D

private theorem capFold {ι : Type*} [Fintype ι] [DecidableEq ι]
    {w : ι → ℝ} {f : Cube ι → ℝ} {D : ℝ} {i j : ι}
    (hij : i ≠ j) (hw : w i = w j) (hc : Cap w f D) :
    Cap w (fun x => f (foldPoint i j false x)) D := by
  intro S hn
  by_cases hj : j ∈ S
  · exact (hn (fold_coeff_hit f hij false hj)).elim
  rw [fold_coeff_away f hij false hj] at hn
  by_cases hs : fourierCoeff f S = 0
  · rw [hs, zero_add] at hn
    have ht := hc _ (right_ne_zero_of_mul hn)
    by_cases hi : i ∈ S
    · have hj' : j ∉ S.erase i := fun h => hj (Finset.mem_of_mem_erase h)
      rw [if_pos hi, Finset.sum_insert hj', ← hw] at ht
      have he := Finset.sum_erase_add S (fun a => w a ^ 2) hi
      linarith only [he, ht]
    · rw [if_neg hi] at ht
      exact (Finset.sum_le_sum_of_subset_of_nonneg
        ((Finset.subset_insert i S).trans (Finset.subset_insert j _))
        (fun a _ _ => sq_nonneg (w a))).trans ht
  · exact hc _ hs

private theorem objFold {ι : Type*} [Fintype ι] [DecidableEq ι]
    {w : ι → ℝ} {f : Cube ι → ℝ} {i j : ι}
    (hij : i ≠ j) (hw : w i = w j)
    (hz : ∀ a, a ≠ i → a ≠ j → fourierCoeff f (insert j (insert i {a})) = 0) :
    obj w (fun x => f (foldPoint i j false x)) = obj w f := by
  let V := (Finset.univ.erase j).erase i
  let F (a : ι) := w a * fourierCoeff (fun x => f (foldPoint i j false x)) {a}
  let c (a : ι) := w a * fourierCoeff f {a}
  have spl (g : ι → ℝ) : ∑ a, g a = (∑ a ∈ V, g a) + g i + g j := by
    have hi : i ∈ (Finset.univ : Finset ι).erase j :=
      Finset.mem_erase.mpr ⟨hij, Finset.mem_univ _⟩
    dsimp only [V]
    rw [Finset.sum_erase_add _ _ hi, Finset.sum_erase_add _ _ (Finset.mem_univ j)]
  have hj0 : F j = 0 := by
    simp only [F, fold_coeff_hit f hij false (Finset.mem_singleton_self j), mul_zero]
  have hi' : F i = c i + c j := by
    have he := fold_coeff_away f hij false (S := {i}) (by simp [Ne.symm hij])
    simpa [F, c, hw, sign, mul_add] using congrArg (fun z => w i * z) he
  have hfar : ∑ a ∈ V, F a = ∑ a ∈ V, c a := by
    apply Finset.sum_congr rfl
    intro a ha
    have hai := (Finset.mem_erase.mp ha).1
    have haj := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
    have he := fold_coeff_away f hij false (S := {a}) (by simp [Ne.symm haj])
    have hn : i ∉ ({a} : Finset ι) := by simp [Ne.symm hai]
    simp only [if_neg hn, hz a hai haj, mul_zero, add_zero] at he
    exact congrArg (fun z => w a * z) he
  change (∑ a, F a) = ∑ a, c a
  rw [spl F, spl c, hfar, hi', hj0]
  ring

private theorem objAsAvg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℝ) (f : Cube ι → ℝ) :
    obj w f = average (fun x => f x * ∑ a, w a * sign (x a)) := by
  calc
    _ = ∑ a, average (fun x => w a * (f x * character {a} x)) := by
      unfold obj
      apply Finset.sum_congr rfl
      intro a _
      rw [coeffAvg (inferInstance : Fintype (Cube ι)), cut_avg_scale]
    _ = average (fun x => ∑ a, w a * (f x * character {a} x)) :=
      (cut_avg_sum Finset.univ (fun a x => w a * (f x * character {a} x))).symm
    _ = _ := by
      apply congrArg average
      funext x
      simp only [character, Finset.prod_singleton, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring

def weight (t : ℝ) (i : Fin 8) : ℝ :=
  1 + (if i = 0 then t-1 else 0) + (if i = 1 then t-1 else 0)

private def eps (b : Bool) : ℤ := if b then -1 else 1
private def H (x : Cube (Fin 8)) : ℤ := eps (x 0) + eps (x 1)
private def L2 (x : Cube (Fin 8)) : ℤ := H x + ∑ i, eps (x i)

set_option maxHeartbeats 0 in
private theorem momentCheck :
    (∑ x : Cube (Fin 8), |H x|) = 256 ∧
    (∑ x : Cube (Fin 8), |L2 x|) = 760 := by decide

private theorem linForm (t : ℝ) (x : Cube (Fin 8)) :
    ∑ i, weight t i * sign (x i) = (t-2)*(H x : ℝ) + (L2 x : ℝ) := by
  have hs (i : Fin 8) : (eps (x i) : ℝ) = sign (x i) := by
    cases e : x i <;> norm_num [eps, sign, e]
  simp [weight, add_mul, ite_mul, Finset.sum_add_distrib, L2, H, hs] <;> ring

theorem objBound {t : ℝ} (ht : 2 ≤ t) (f : Cube (Fin 8) → ℝ) (hf : IsBoolean f) :
    obj (weight t) f ≤ t - 2 + 95/32 := by
  have hH : (∑ x : Cube (Fin 8), ((|H x| : ℤ) : ℝ)) = 256 := by
    exact_mod_cast momentCheck.1
  have hL : (∑ x : Cube (Fin 8), ((|L2 x| : ℤ) : ℝ)) = 760 := by
    exact_mod_cast momentCheck.2
  have hp (x : Cube (Fin 8)) :
      f x * (∑ a, weight t a * sign (x a)) ≤
        (t-2)*((|H x| : ℤ) : ℝ) + ((|L2 x| : ℤ) : ℝ) := by
    rw [linForm]
    calc
      _ ≤ |(t-2)*(H x : ℝ) + (L2 x : ℝ)| := by
        rcases hf x with he | he
        · rw [he, neg_one_mul]; exact neg_le_abs _
        · rw [he, one_mul]; exact le_abs_self _
      _ ≤ _ := by
        simpa only [abs_mul, abs_of_nonneg (sub_nonneg.mpr ht), Int.cast_abs] using
          abs_add_le ((t-2)*(H x : ℝ)) (L2 x : ℝ)
  have he := Finset.sum_le_sum (s := Finset.univ) (fun x _ => hp x)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hH, hL] at he
  have hc : Fintype.card (Cube (Fin 8)) = 256 := by simp [Cube]
  rw [objAsAvg, average, hc]
  change (256 : ℝ)⁻¹ * _ ≤ _
  linarith only [he]

private theorem cap_lt_triple {t D : ℝ} (ht : 2 ≤ t)
    (hwin : Real.sqrt D < t - 2 + 95/32) : D < 2*t^2+1 := by
  by_contra! h
  have hd : 0 ≤ D := (show 0 ≤ 2*t^2+1 by positivity).trans h
  have hlt : Real.sqrt D < t+1 := by linarith only [hwin]
  have hsq := mul_self_lt_mul_self (Real.sqrt_nonneg D) hlt
  have ht0 : 0 ≤ t := by linarith only [ht]
  nlinarith only [Real.sq_sqrt hd, hsq, h, mul_nonneg ht0 (sub_nonneg.mpr ht)]

theorem lossless {t D : ℝ} (ht : 2 ≤ t) {f : Cube (Fin 8) → ℝ}
    (hf : IsBoolean f) (hc : Cap (weight t) f D)
    (win : Real.sqrt D < obj (weight t) f) :
    let g := fun x => f (foldPoint (0 : Fin 8) 1 false x)
    IsBoolean g ∧ obj (weight t) g = obj (weight t) f ∧ Cap (weight t) g D ∧
      ∀ S : Finset (Fin 8), 1 ∈ S → fourierCoeff g S = 0 := by
  have hD := cap_lt_triple ht (lt_of_lt_of_le win (objBound ht f hf))
  have h0 : weight t 0 = t := by norm_num [weight] <;> ring
  have h1 : weight t 1 = t := by norm_num [weight] <;> ring
  have hz (a : Fin 8) (ha0 : a ≠ 0) (ha1 : a ≠ 1) :
      fourierCoeff f (insert 1 (insert 0 {a})) = 0 := by
    by_contra hn
    have he := hc _ hn
    have hn1 : (1 : Fin 8) ∉ insert 0 {a} := by
      simp [Ne.symm ha1, show (1 : Fin 8) ≠ 0 by decide]
    have hn0 : (0 : Fin 8) ∉ ({a} : Finset (Fin 8)) := by simp [Ne.symm ha0]
    have ha : weight t a = 1 := by simp [weight, ha0, ha1]
    rw [Finset.sum_insert hn1, Finset.sum_insert hn0, Finset.sum_singleton, h1, h0, ha] at he
    linarith only [he, hD]
  have h01 : (0 : Fin 8) ≠ 1 := by decide
  exact ⟨fun x => hf _, objFold h01 (h0.trans h1.symm) hz,
    capFold h01 (h0.trans h1.symm) hc, fun S hs => fold_coeff_hit f h01 false hs⟩

end EightFold
```
