```lean
namespace EvenStencil

noncomputable section

open scoped Classical

set_option maxHeartbeats 1800000

variable {ι κ : Type*}

def penalty (t : ℝ) : ℝ :=
  sSup (Set.range fun k : ℤ => 4 * (k : ℝ) * (t - k))

private theorem penalty_bdd (t : ℝ) :
    BddAbove (Set.range fun k : ℤ => 4 * (k : ℝ) * (t - k)) := by
  refine ⟨t^2, ?_⟩
  rintro _ ⟨k, rfl⟩
  nlinarith only [sq_nonneg (t - 2 * (k : ℝ))]

theorem term_le_penalty (t : ℝ) (k : ℤ) :
    4 * (k : ℝ) * (t - k) ≤ penalty t :=
  le_csSup (penalty_bdd t) ⟨k, rfl⟩

theorem penalty_zero {t : ℝ} (h : |t| ≤ 1) : penalty t = 0 := by
  obtain ⟨hl, hu⟩ := abs_le.mp h
  apply le_antisymm
  · apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨k, rfl⟩
    rcases lt_trichotomy k 0 with hk | hk | hk
    · have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    · subst k
      norm_num
    · have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  · simpa using term_le_penalty t 0

def symbol [Fintype κ] (m : κ → ℤ) (u : κ → Cube ι) (s : Finset ι) : ℝ :=
  ∑ j, (m j : ℝ) * character s (u j)

private def shift (u : Cube ι) : Cube ι ≃ Cube ι where
  toFun x i := Bool.xor (x i) (u i)
  invFun x i := Bool.xor (x i) (u i)
  left_inv x := by
    funext i
    change Bool.xor (Bool.xor (x i) (u i)) (u i) = x i
    cases x i <;> cases u i <;> rfl
  right_inv x := by
    funext i
    change Bool.xor (Bool.xor (x i) (u i)) (u i) = x i
    cases x i <;> cases u i <;> rfl

private theorem twice (u x : Cube ι) : shift u (shift u x) = x :=
  (shift u).left_inv x

private theorem char_shift (s : Finset ι) (u x : Cube ι) :
    character s (shift u x) = character s x * character s u := by
  have bit (b c : Bool) : sign (Bool.xor b c) = sign b * sign c := by
    cases b <;> cases c <;> norm_num [sign]
  simp only [character, shift, Equiv.coe_fn_mk, bit, Finset.prod_mul_distrib]

private theorem mix {α β : Type*} [Fintype α] [Fintype β]
    (w : β → ℝ) (g : β → α → ℝ) :
    average (fun x => ∑ j, w j * g j x) = ∑ j, w j * average (g j) := by
  unfold average
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.mul_sum]
  ring

private theorem av_affine_bound {α : Type*} [Fintype α]
    (g h j : α → ℝ) (A B C : ℝ)
    (pt : ∀ x, A * g x ≤ B * h x + C * j x) :
    A * average g ≤ B * average h + C * average j := by
  let c : ℝ := (Fintype.card α : ℝ)⁻¹
  calc
    _ = c * (∑ x, A * g x) := by
      rw [← Finset.mul_sum]
      unfold average
      dsimp only [c]
      ring
    _ ≤ c * ∑ x, (B * h x + C * j x) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => pt x)
        (by dsimp only [c]; positivity)
    _ = _ := by
      simp only [c, average, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring

variable [Fintype ι]

private theorem coeff_av (f : Cube ι → ℝ) (s : Finset ι) :
    fourierCoeff f s = average (fun x => f x * character s x) := by
  unfold fourierCoeff
  first
  | rfl
  | exact congrArg (fun I : Fintype (Cube ι) =>
      @average (Cube ι) I (fun x => f x * character s x)) (Subsingleton.elim _ _)

private theorem dual (x y : Cube ι) :
    (∑ s : Finset ι, character s x * character s y) =
      if x = y then (Fintype.card (Cube ι) : ℝ) else 0 := by
  calc
    _ = ∏ i, (1 + sign (x i) * sign (y i)) := by
      rw [Finset.prod_one_add]
      simp [character, Finset.prod_mul_distrib]
    _ = _ := by
      by_cases h : x = y
      · subst y
        have bit (b : Bool) : 1 + sign b * sign b = 2 := by
          cases b <;> norm_num [sign]
        simp [bit, Cube, Fintype.card_pi]
      · rw [if_neg h]
        obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
          by_contra! hn
          exact h (funext hn)
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        cases hx : x i <;> cases hy : y i <;> simp_all [sign]

private theorem inversion (f : Cube ι → ℝ) (x : Cube ι) :
    (∑ s : Finset ι, fourierCoeff f s * character s x) = f x := by
  let c : ℝ := Fintype.card (Cube ι)
  have hc : c ≠ 0 := by
    dsimp [c]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Cube ι)).ne'
  calc
    _ = c⁻¹ * ∑ s : Finset ι, ∑ y : Cube ι, f y * (character s y * character s x) := by
      simp only [coeff_av, average, c, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    _ = c⁻¹ * ∑ y : Cube ι, f y * (∑ s : Finset ι, character s y * character s x) := by
      congr 1
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = c⁻¹ * (f x * c) := by simp [dual, mul_ite, c]
    _ = _ := by field_simp [hc]

private theorem spectral_energy (f : Cube ι → ℝ) :
    average (fun x => (f x)^2) = ∑ s : Finset ι, (fourierCoeff f s)^2 := by
  calc
    _ = average (fun x => ∑ s : Finset ι, fourierCoeff f s * (f x * character s x)) := by
      apply congrArg average
      funext x
      calc
        _ = (∑ s : Finset ι, fourierCoeff f s * character s x) * f x := by
          rw [inversion, pow_two]
        _ = _ := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro s _
          ring
    _ = ∑ s : Finset ι, fourierCoeff f s * fourierCoeff f s := by
      simpa only [coeff_av] using
        mix (fourierCoeff f) (fun s x => f x * character s x)
    _ = _ := by simp only [pow_two]

private theorem coeff_shift (f : Cube ι → ℝ) (u : Cube ι) (s : Finset ι) :
    fourierCoeff (fun x => f (shift u x)) s = fourierCoeff f s * character s u := by
  have H := (shift u).sum_comp (fun x => f (shift u x) * character s x)
  change (∑ x : Cube ι, f (shift u (shift u x)) * character s (shift u x)) =
    ∑ x : Cube ι, f (shift u x) * character s x at H
  simp only [twice] at H
  simp only [coeff_av, average]
  change (Fintype.card (Cube ι) : ℝ)⁻¹ * (∑ x : Cube ι, f (shift u x) * character s x) =
    ((Fintype.card (Cube ι) : ℝ)⁻¹ * ∑ x : Cube ι, f x * character s x) * character s u
  rw [← H]
  simp only [char_shift, ← mul_assoc, ← Finset.sum_mul]

private theorem pairing (h : Cube ι → ℝ) (r : ι → ℝ) :
    average (fun x => h x * (∑ i, r i * sign (x i))) =
      ∑ i, fourierCoeff h {i} * r i := by
  have pt (x : Cube ι) : h x * (∑ i, r i * sign (x i)) =
      ∑ i, r i * (h x * character {i} x) := by
    simp only [character, Finset.prod_singleton, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  calc
    _ = average (fun x => ∑ i, r i * (h x * character {i} x)) :=
      congrArg average (funext pt)
    _ = ∑ i, r i * fourierCoeff h {i} := by
      simpa only [coeff_av] using mix r (fun i x => h x * character {i} x)
    _ = _ := Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- A translate disagrees with the original table on a set whose mass is
determined by the spectrum. Its contribution to any linear score pays at
most the threshold on that set, plus the unconditional excess over it. -/
theorem translate_tail_cut (f : Cube ι → ℝ) (hf : IsBoolean f)
    (v : Cube ι) (r : ι → ℝ) (t : ℝ) :
    (∑ i, fourierCoeff f {i} * (1 - character {i} v) * r i) ≤
      (t / 2) * (∑ s : Finset ι, (fourierCoeff f s * (1 - character s v))^2) +
      2 * average (fun x : Cube ι => max 0 (|∑ i, r i * sign (x i)| - t)) := by
  let h (x : Cube ι) := f x - f (shift v x)
  have ch (s : Finset ι) : fourierCoeff h s = fourierCoeff f s * (1 - character s v) := by
    have sub : fourierCoeff h s =
        fourierCoeff f s - fourierCoeff (fun x => f (shift v x)) s := by
      simp only [coeff_av, average, h, sub_mul, Finset.sum_sub_distrib, mul_sub]
    rw [sub, coeff_shift]
    ring
  have H := av_affine_bound
    (fun x : Cube ι => h x * (∑ i, r i * sign (x i))) (fun x => (h x)^2)
    (fun x => max 0 (|∑ i, r i * sign (x i)| - t)) 1 (t / 2) 2 (by
      intro x
      let V : ℝ := ∑ i, r i * sign (x i)
      change 1 * (h x * V) ≤ (t / 2) * (h x)^2 + 2 * max 0 (|V| - t)
      have p := le_max_left (0 : ℝ) (|V| - t)
      have q := le_max_right (0 : ℝ) (|V| - t)
      have a := le_abs_self V
      have b := neg_le_abs V
      rcases hf x with hx | hx <;> rcases hf (shift v x) with hy | hy <;>
        dsimp only [h] <;> rw [hx, hy] <;> linarith only [p, q, a, b])
  simpa only [one_mul, pairing, spectral_energy, ch] using H

variable [Fintype κ]

private def stencil (f : Cube ι → ℝ) (m : κ → ℤ) (u : κ → Cube ι) (x : Cube ι) : ℝ :=
  ∑ j, (m j : ℝ) * f (shift (u j) x)

private theorem coeff_stencil (f : Cube ι → ℝ) (m : κ → ℤ) (u : κ → Cube ι)
    (s : Finset ι) :
    fourierCoeff (stencil f m u) s = fourierCoeff f s * symbol m u s := by
  have point (x : Cube ι) : stencil f m u x * character s x =
      ∑ j, (m j : ℝ) * (f (shift (u j) x) * character s x) := by
    simp only [stencil, Finset.sum_mul, mul_assoc]
  calc
    _ = average (fun x => ∑ j, (m j : ℝ) * (f (shift (u j) x) * character s x)) := by
      rw [coeff_av]
      exact congrArg average (funext point)
    _ = ∑ j, (m j : ℝ) * fourierCoeff (fun x => f (shift (u j) x)) s := by
      simpa only [coeff_av] using
        mix (fun j => (m j : ℝ)) (fun j x => f (shift (u j) x) * character s x)
    _ = _ := by
      simp only [coeff_shift, symbol, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring

private theorem even_value (f : Cube ι → ℝ) (hf : IsBoolean f)
    (m : κ → ℤ) (u : κ → Cube ι) (hm : Even (∑ j, m j)) (x : Cube ι) :
    ∃ k : ℤ, stencil f m u x = 2 * (k : ℝ) := by
  obtain ⟨l, hl⟩ := hm
  let c (j : κ) : ℤ := if f (shift (u j) x) = -1 then -m j else 0
  have one (j : κ) : (m j : ℝ) * f (shift (u j) x) = (m j : ℝ) + 2 * (c j : ℝ) := by
    rcases hf (shift (u j) x) with h | h <;> norm_num [c, h] <;> ring
  have total : (∑ j, (m j : ℝ)) = (l : ℝ) + (l : ℝ) := by exact_mod_cast hl
  refine ⟨l + ∑ j, c j, ?_⟩
  simp only [stencil, one, Finset.sum_add_distrib, ← Finset.mul_sum, total,
    Int.cast_add, Int.cast_sum]
  ring

theorem singleton_stencil_cut (f : Cube ι → ℝ) (hf : IsBoolean f)
    (m : κ → ℤ) (u : κ → Cube ι) (hm : Even (∑ j, m j)) (r : ι → ℝ) :
    2 * (∑ i, fourierCoeff f {i} * symbol m u {i} * r i) ≤
      (∑ s : Finset ι, (fourierCoeff f s * symbol m u s)^2) +
      average (fun x : Cube ι => penalty (∑ i, r i * sign (x i))) := by
  have H := av_affine_bound
    (fun x : Cube ι => stencil f m u x * (∑ i, r i * sign (x i)))
    (fun x => (stencil f m u x)^2) (fun x => penalty (∑ i, r i * sign (x i)))
    2 1 1 (by
      intro x
      obtain ⟨k, hk⟩ := even_value f hf m u hm x
      rw [hk]
      nlinarith only [term_le_penalty (∑ i, r i * sign (x i)) k])
  simpa only [one_mul, pairing, spectral_energy, coeff_stencil] using H

theorem flat_stencil_bound (f : Cube ι → ℝ) (hf : IsBoolean f)
    (m : κ → ℤ) (u : κ → Cube ι) (hm : Even (∑ j, m j)) (K D v : ℝ)
    (flat : ∀ i, symbol m u {i} = K)
    (cap : ∀ s, fourierCoeff f s ≠ 0 → (symbol m u s)^2 ≤ D) :
    2 * (K * v) * singletonSum f ≤ D +
      average (fun x : Cube ι => penalty (∑ i, v * sign (x i))) := by
  have sq (x : Cube ι) : (f x)^2 = 1 := by
    rcases hf x with h | h <;> rw [h] <;> norm_num
  have mass : (∑ s : Finset ι, (fourierCoeff f s)^2) = 1 := by
    rw [← spectral_energy]
    simp [average, sq]
  have bound : (∑ s : Finset ι, (fourierCoeff f s * symbol m u s)^2) ≤ D := by
    calc
      _ ≤ ∑ s : Finset ι, (fourierCoeff f s)^2 * D := by
        apply Finset.sum_le_sum
        intro s _
        by_cases hs : fourierCoeff f s = 0
        · simp [hs]
        · rw [mul_pow]
          exact mul_le_mul_of_nonneg_left (cap s hs) (sq_nonneg _)
      _ = D := by rw [← Finset.sum_mul, mass, one_mul]
  calc
    _ = 2 * (∑ i, fourierCoeff f {i} * symbol m u {i} * v) := by
      simp only [flat, singletonSum, ← Finset.sum_mul]
      ring
    _ ≤ _ := (singleton_stencil_cut f hf m u hm (fun _ => v)).trans
      (add_le_add bound (le_refl _))

end

end EvenStencil
```
