```lean
namespace BernsteinBridge

open Polynomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def radial (v : Finset ι → ℝ) : ℝ[X] :=
  ∑ s, C (v s) * X ^ s.card

private theorem coeffSum {α : Type*} (T : Finset α) (v : α → ℝ[X]) (k : ℕ) :
    (∑ i ∈ T, v i).coeff k = ∑ i ∈ T, (v i).coeff k := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert i T hi ih => simp only [Finset.sum_insert hi, coeff_add, ih]

private theorem first (v : Finset ι → ℝ) :
    (radial v).coeff 1 = ∑ i, v {i} := by
  classical
  have split (s : Finset ι) :
      (if s.card = 1 then v s else 0) =
        ∑ i : ι, if s = {i} then v {i} else 0 := by
    by_cases h : s.card = 1
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h
      simp
    · rw [if_neg h]
      symm
      apply Finset.sum_eq_zero
      intro i _
      exact if_neg (by rintro rfl; simp at h)
  calc
    _ = ∑ s : Finset ι, (if s.card = 1 then v s else 0) := by
      simp [radial, coeffSum, coeff_C_mul, coeff_X_pow, mul_ite, eq_comm]
    _ = ∑ i : ι, ∑ s : Finset ι, if s = {i} then v {i} else 0 := by
      simp only [split]
      rw [Finset.sum_comm]
    _ = _ := by simp

private theorem weight_poly (x : Cube ι) :
    (∏ i : ι, (1 + C (sign (x i)) * X)) = radial (fun s => character s x) := by
  classical
  rw [Finset.prod_one_add]
  simp [radial, character, Finset.prod_mul_distrib]

noncomputable def score (x : Cube ι) : ℝ := ∑ i, sign (x i)

private theorem score_sq :
    average (fun x : Cube ι => (score x)^2) = Fintype.card ι := by
  classical
  have one (i : ι) (x : Cube ι) : sign (x i) * sign (x i) = 1 := by
    cases h : x i <;> norm_num [sign, h]
  have orth (i j : ι) :
      average (fun x : Cube ι => sign (x i) * sign (x j)) = if i = j then 1 else 0 := by
    by_cases h : i = j
    · subst j
      simp [one, average]
    · simpa [CylinderCharge.density, character, h] using
        CylinderCharge.density_character (fun _ : ι => (0 : ℝ)) {i,j}
  have swap (v : ι → Cube ι → ℝ) :
      average (fun x => ∑ i, v i x) = ∑ i, average (v i) := by
    unfold average
    rw [Finset.sum_comm, Finset.mul_sum]
  calc
    _ = average (fun x : Cube ι => ∑ i, ∑ j, sign (x i) * sign (x j)) := by
      apply congrArg average
      funext x
      rw [score, pow_two, Finset.sum_mul]
      simp only [Finset.mul_sum]
    _ = ∑ i : ι, ∑ j : ι, average (fun x : Cube ι => sign (x i) * sign (x j)) := by
      rw [swap (fun i x => ∑ j : ι, sign (x i) * sign (x j))]
      exact Finset.sum_congr rfl fun i _ => swap (fun j x => sign (x i) * sign (x j))
    _ = _ := by simp [orth]

noncomputable def model {κ : Type*} [Fintype κ] (b : Cube κ → ℝ) : ℝ[X] :=
  C ((Fintype.card (Cube κ) : ℝ)⁻¹) *
    ∑ x : Cube κ, C (b x) * ∏ i, (1 + C (sign (x i)) * X)

private theorem model_first (b : Cube ι → ℝ) :
    (model b).coeff 1 = average (fun x => b x * score x) := by
  classical
  rw [model, coeff_C_mul, coeffSum, average]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  rw [coeff_C_mul, weight_poly, first]
  simp [score, character]

def Represents (f : Cube ι → ℝ) (a : ℝ) (m : ℕ) (b : Cube (Fin m) → ℝ) : Prop :=
  radial (fun s => fourierCoeff f s * a ^ s.card) = model b

theorem score_identity (f : Cube ι → ℝ) (a : ℝ) (m : ℕ)
    (b : Cube (Fin m) → ℝ) (rep : Represents f a m b) :
    a * singletonSum f = average (fun x => b x * score x) := by
  classical
  calc
    _ = (radial (fun s => fourierCoeff f s * a ^ s.card)).coeff 1 := by
      rw [first]
      simp only [Finset.card_singleton, pow_one, singletonSum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    _ = (model b).coeff 1 := congrArg (fun p : ℝ[X] => p.coeff 1) rep
    _ = _ := model_first b

private theorem bounded_score (m : ℕ) (b : Cube (Fin m) → ℝ) (B : ℝ)
    (hb : ∀ x, |b x| ≤ B) :
    (average (fun x => b x * score x)) ^ 2 ≤ B^2 * m := by
  classical
  let c : ℝ := Fintype.card (Cube (Fin m))
  have hc : 0 < c := by
    dsimp [c]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Cube (Fin m)))
  have he : (∑ x : Cube (Fin m), (score x)^2) = c*m := by
    have H := score_sq (ι := Fin m)
    change c⁻¹ * _ = _ at H
    simpa [← mul_assoc, hc.ne', c] using congrArg (fun r : ℝ => c*r) H
  have hB : (∑ x, (b x)^2) ≤ c*B^2 := by
    calc
      _ ≤ ∑ _x : Cube (Fin m), B^2 := by
        apply Finset.sum_le_sum
        intro x _
        have hh := hb x
        nlinarith only [sq_abs (b x), mul_nonneg (sub_nonneg.mpr hh)
          (add_nonneg ((abs_nonneg _).trans hh) (abs_nonneg (b x)))]
      _ = _ := by simp [c]
  have H := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ b
    (fun x : Cube (Fin m) => score x)
  rw [he] at H
  change (c⁻¹ * _)^2 ≤ _
  rw [mul_pow, inv_pow, ← div_eq_inv_mul]
  apply (div_le_iff₀ (sq_pos_of_pos hc)).mpr
  calc
    _ ≤ _ := H
    _ ≤ (c*B^2)*(c*m) := mul_le_mul_of_nonneg_right hB (by positivity)
    _ = _ := by ring

theorem sufficient (a B : ℝ) (K : ℕ) (ha : 0 < a) (hB : 0 ≤ B)
    (cert : ∀ n : ℕ, ∀ f : Cube (Fin n) → ℝ, IsBoolean f →
      ∃ b : Cube (Fin (K * fourierDegree f)) → ℝ,
        Represents f a (K * fourierDegree f) b ∧ ∀ x, |b x| ≤ B) : P := by
  refine ⟨B * Real.sqrt K / a, ?_⟩
  intro n f hf
  obtain ⟨b, rep, hb⟩ := cert n f hf
  have H := bounded_score _ b B hb
  rw [← score_identity _ _ _ _ rep, Nat.cast_mul] at H
  have root := Real.sqrt_le_sqrt H
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (sq_nonneg B),
    Real.sqrt_sq_eq_abs, abs_of_nonneg hB, Real.sqrt_mul (by positivity)] at root
  have ht := (le_abs_self (a * singletonSum f)).trans root
  apply le_of_mul_le_mul_left (a := a) _ ha
  calc
    _ ≤ _ := ht
    _ = _ := by field_simp <;> ring

end BernsteinBridge
```
