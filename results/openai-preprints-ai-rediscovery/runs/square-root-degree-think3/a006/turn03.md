```lean
namespace EvenStencil

noncomputable section

variable {ι κ : Type*}

/-- The exact correction for testing an even integer against a real score:
it is the least `c` such that `2*z*t ≤ z^2 + c` for every even integer `z`. -/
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
  left_inv x := by funext i; cases x i <;> cases u i <;> rfl
  right_inv x := by funext i; cases x i <;> cases u i <;> rfl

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
  classical
  unfold average
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.mul_sum]
  ring

variable [Fintype ι] [DecidableEq ι]

private theorem dual (x y : Cube ι) :
    (∑ s : Finset ι, character s x * character s y) =
      if x = y then (Fintype.card (Cube ι) : ℝ) else 0 := by
  classical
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
  classical
  let c : ℝ := Fintype.card (Cube ι)
  have hc : c ≠ 0 := by
    dsimp [c]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Cube ι)).ne'
  calc
    _ = c⁻¹ * ∑ s : Finset ι, ∑ y : Cube ι, f y * (character s y * character s x) := by
      simp only [fourierCoeff, average, c, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    _ = c⁻¹ * ∑ y : Cube ι, f y * (∑ s : Finset ι, character s y * character s x) := by
      congr 1
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = c⁻¹ * (f x * c) := by simp [dual, mul_ite, c]
    _ = _ := by field_simp [hc]

private theorem spectral_energy (f : Cube ι → ℝ) :
    average (fun x => (f x)^2) = ∑ s : Finset ι, (fourierCoeff f s)^2 := by
  classical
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
    _ = ∑ s : Finset ι, fourierCoeff f s * fourierCoeff f s :=
      mix (fourierCoeff f) (fun s x => f x * character s x)
    _ = _ := by simp only [pow_two]

private theorem coeff_shift (f : Cube ι → ℝ) (u : Cube ι) (s : Finset ι) :
    fourierCoeff (fun x => f (shift u x)) s = fourierCoeff f s * character s u := by
  classical
  have H := (shift u).sum_comp (fun x => f (shift u x) * character s x)
  change (∑ x : Cube ι, f (shift u (shift u x)) * character s (shift u x)) =
    ∑ x : Cube ι, f (shift u x) * character s x at H
  simp only [twice] at H
  unfold fourierCoeff average
  rw [← H]
  simp only [char_shift, ← mul_assoc, ← Finset.sum_mul]

variable [Fintype κ]

private def stencil (f : Cube ι → ℝ) (m : κ → ℤ) (u : κ → Cube ι) (x : Cube ι) : ℝ :=
  ∑ j, (m j : ℝ) * f (shift (u j) x)

private theorem coeff_stencil (f : Cube ι → ℝ) (m : κ → ℤ) (u : κ → Cube ι)
    (s : Finset ι) :
    fourierCoeff (stencil f m u) s = fourierCoeff f s * symbol m u s := by
  classical
  have point (x : Cube ι) : stencil f m u x * character s x =
      ∑ j, (m j : ℝ) * (f (shift (u j) x) * character s x) := by
    simp only [stencil, Finset.sum_mul, mul_assoc]
  calc
    _ = average (fun x => ∑ j, (m j : ℝ) * (f (shift (u j) x) * character s x)) :=
      congrArg average (funext point)
    _ = ∑ j, (m j : ℝ) * fourierCoeff (fun x => f (shift (u j) x)) s :=
      mix (fun j => (m j : ℝ)) (fun j x => f (shift (u j) x) * character s x)
    _ = _ := by
      simp only [coeff_shift, symbol, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring

private theorem even_value (f : Cube ι → ℝ) (hf : IsBoolean f)
    (m : κ → ℤ) (u : κ → Cube ι) (hm : Even (∑ j, m j)) (x : Cube ι) :
    ∃ k : ℤ, stencil f m u x = 2 * (k : ℝ) := by
  classical
  obtain ⟨l, hl⟩ := hm
  let c (j : κ) : ℤ := if f (shift (u j) x) = -1 then -m j else 0
  have one (j : κ) : (m j : ℝ) * f (shift (u j) x) = (m j : ℝ) + 2 * (c j : ℝ) := by
    rcases hf (shift (u j) x) with h | h <;> simp [c, h] <;> ring
  have total : (∑ j, (m j : ℝ)) = (l : ℝ) + (l : ℝ) := by exact_mod_cast hl
  refine ⟨l + ∑ j, c j, ?_⟩
  simp only [stencil, one, Finset.sum_add_distrib, ← Finset.mul_sum, total,
    Int.cast_add, Int.cast_sum]
  ring

/-- An even integer combination of translates gives a bound involving the
actual squared Fourier masses. The score penalty vanishes on `[-1,1]`. -/
theorem singleton_stencil_cut (f : Cube ι → ℝ) (hf : IsBoolean f)
    (m : κ → ℤ) (u : κ → Cube ι) (hm : Even (∑ j, m j)) (r : ι → ℝ) :
    2 * (∑ i, fourierCoeff f {i} * symbol m u {i} * r i) ≤
      (∑ s : Finset ι, (fourierCoeff f s * symbol m u s)^2) +
      average (fun x : Cube ι => penalty (∑ i, r i * sign (x i))) := by
  classical
  let h := stencil f m u
  let v (x : Cube ι) := ∑ i, r i * sign (x i)
  have cross : average (fun x => h x * v x) =
      ∑ i, fourierCoeff f {i} * symbol m u {i} * r i := by
    have pt (x : Cube ι) : h x * v x =
        ∑ i, r i * (h x * character {i} x) := by
      simp only [v, character, Finset.prod_singleton, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    calc
      _ = average (fun x => ∑ i, r i * (h x * character {i} x)) :=
        congrArg average (funext pt)
      _ = ∑ i, r i * fourierCoeff h {i} := mix r (fun i x => h x * character {i} x)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [show fourierCoeff h {i} = _ from coeff_stencil f m u {i}, mul_comm]
  have en : average (fun x => (h x)^2) =
      ∑ s : Finset ι, (fourierCoeff f s * symbol m u s)^2 := by
    simp only [spectral_energy, h, coeff_stencil]
  have pt (x : Cube ι) : 2 * (h x * v x) ≤ (h x)^2 + penalty (v x) := by
    obtain ⟨k, hk⟩ := even_value f hf m u hm x
    change 2 * (stencil f m u x * v x) ≤ (stencil f m u x)^2 + penalty (v x)
    rw [hk]
    nlinarith only [term_le_penalty (v x) k]
  have tot := Finset.sum_le_sum (s := Finset.univ) (fun x _ => pt x)
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at tot
  rw [← cross, ← en]
  unfold average
  have H := mul_le_mul_of_nonneg_left tot
    (show 0 ≤ (Fintype.card (Cube ι) : ℝ)⁻¹ by positivity)
  change 2 * ((Fintype.card (Cube ι) : ℝ)⁻¹ * ∑ x, h x * v x) ≤
    (Fintype.card (Cube ι) : ℝ)⁻¹ * (∑ x, (h x)^2) +
    (Fintype.card (Cube ι) : ℝ)⁻¹ * ∑ x, penalty (v x)
  nlinarith only [H]

/-- A support-only certificate: a stencil with constant singleton multiplier
`K` pays its largest squared multiplier on support, not the sum of those
multipliers. The score scale `v` can be chosen after the stencil. -/
theorem flat_stencil_bound (f : Cube ι → ℝ) (hf : IsBoolean f)
    (m : κ → ℤ) (u : κ → Cube ι) (hm : Even (∑ j, m j)) (K D v : ℝ)
    (flat : ∀ i, symbol m u {i} = K)
    (cap : ∀ s, fourierCoeff f s ≠ 0 → (symbol m u s)^2 ≤ D) :
    2 * (K * v) * singletonSum f ≤ D +
      average (fun x : Cube ι => penalty (∑ i, v * sign (x i))) := by
  classical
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
