```lean
namespace SwitchedFlat

/-- Fix the cube enumeration in one place, independently of local
`DecidableEq` instances used for the spectral masks. -/
noncomputable def cubeMean {ι : Type*} [Fintype ι] (v : Cube ι → ℝ) : ℝ := by
  classical
  exact average v

private theorem mean_as_average {ι : Type*} [Fintype ι] [I : Fintype (Cube ι)]
    (v : Cube ι → ℝ) : cubeMean v = average v := by
  unfold cubeMean
  exact congrArg (fun J : Fintype (Cube ι) => @average _ J v) (Subsingleton.elim _ I)

private theorem average_linear {α κ : Type*} [Fintype α]
    (A : Finset κ) (w : κ → ℝ) (g : κ → α → ℝ) :
    (∑ i ∈ A, w i * average (g i)) =
      average (fun x => ∑ i ∈ A, w i * g i x) := by
  classical
  unfold average
  calc
    _ = ∑ i ∈ A, (Fintype.card α : ℝ)⁻¹ * (∑ x, w i * g i x) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.mul_sum]
      ring
    _ = _ := by
      rw [← Finset.mul_sum]
      congr 1
      exact Finset.sum_comm

theorem mean_linear {ι κ : Type*} [Fintype ι]
    (A : Finset κ) (w : κ → ℝ) (g : κ → Cube ι → ℝ) :
    (∑ i ∈ A, w i * cubeMean (g i)) =
      cubeMean (fun x => ∑ i ∈ A, w i * g i x) := by
  classical
  simp only [mean_as_average]
  exact average_linear A w g

private theorem mean_add {ι : Type*} [Fintype ι] (f g : Cube ι → ℝ) :
    cubeMean (fun x => f x + g x) = cubeMean f + cubeMean g := by
  simp only [cubeMean, average, Finset.sum_add_distrib, mul_add]

private theorem mean_mono {ι : Type*} [Fintype ι] {f g : Cube ι → ℝ}
    (h : ∀ x, f x ≤ g x) : cubeMean f ≤ cubeMean g := by
  unfold cubeMean average
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => h x) (by positivity)

private theorem average_square {α : Type*} [Fintype α] [Nonempty α] (v : α → ℝ) :
    (average v)^2 ≤ average (fun x => (v x)^2) := by
  classical
  let c : ℝ := Fintype.card α
  let m := average v
  have hc : 0 < c := by
    dsimp [c]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card α)
  have he : c * m = ∑ x, v x := by
    change c * (c⁻¹ * _) = _
    rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  have hv : 0 ≤ ∑ x : α, ((v x)^2 - (2*m)*v x + m^2) := by
    apply Finset.sum_nonneg
    intro x _
    nlinarith only [sq_nonneg (v x - m)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hv
  change 0 ≤ (∑ x, (v x)^2) - (2*m)*(∑ x, v x) + c*m^2 at hv
  rw [← he] at hv
  change m^2 ≤ c⁻¹ * (∑ x, (v x)^2)
  apply le_of_mul_le_mul_left (a := c) _ hc
  rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  nlinarith only [hv]

private theorem weighted_coeff_eq {ι κ : Type*} [Fintype ι]
    (f : Cube ι → ℝ) (s : κ → Finset ι) (w : κ → ℝ) (A : Finset κ) :
    (∑ i ∈ A, w i * fourierCoeff f (s i)) =
      cubeMean (fun x => f x * ∑ i ∈ A, w i * character (s i) x) := by
  have hc (i : κ) : fourierCoeff f (s i) =
      cubeMean (fun x => f x * character (s i) x) := rfl
  simp only [hc]
  rw [mean_linear]
  apply congrArg cubeMean
  funext x
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

noncomputable def sliceScore {ι κ : Type*} (sw : Cube ι → Bool)
    (s : κ → Finset ι) (w : κ → ℝ) (A B : Finset κ) (x : Cube ι) : ℝ :=
  if sw x then ∑ i ∈ B, w i * character (s i) x
  else ∑ i ∈ A, w i * character (s i) x

theorem switched_gain_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : Cube ι → ℝ) (sw : Cube ι → Bool)
    (s : κ → Finset ι) (w : κ → ℝ) (A B : Finset κ)
    (hA : ∀ i, i ∉ A → fourierCoeff (fun x => if sw x then 0 else f x) (s i) = 0)
    (hB : ∀ i, i ∉ B → fourierCoeff (fun x => if sw x then f x else 0) (s i) = 0) :
    (∑ i, w i * fourierCoeff f (s i)) =
      cubeMean (fun x => f x * sliceScore sw s w A B x) := by
  classical
  let f₀ : Cube ι → ℝ := fun x => if sw x then 0 else f x
  let f₁ : Cube ι → ℝ := fun x => if sw x then f x else 0
  have splitCoeff (i : κ) : fourierCoeff f (s i) =
      fourierCoeff f₀ (s i) + fourierCoeff f₁ (s i) := by
    have splitAt (x : Cube ι) : f x * character (s i) x =
        f₀ x * character (s i) x + f₁ x * character (s i) x := by
      cases h : sw x <;> simp [f₀, f₁, h]
    simp only [fourierCoeff, average, splitAt, Finset.sum_add_distrib, mul_add]
  have trim (g : Cube ι → ℝ) (C : Finset κ)
      (hg : ∀ i, i ∉ C → fourierCoeff g (s i) = 0) :
      (∑ i, w i * fourierCoeff g (s i)) = ∑ i ∈ C, w i * fourierCoeff g (s i) := by
    symm
    apply Finset.sum_subset (Finset.subset_univ C)
    intro i _ hi
    rw [hg i hi, mul_zero]
  simp only [splitCoeff, mul_add, Finset.sum_add_distrib]
  rw [trim f₀ A hA, trim f₁ B hB, weighted_coeff_eq f₀, weighted_coeff_eq f₁,
    ← mean_add]
  apply congrArg cubeMean
  funext x
  cases h : sw x <;> simp [sliceScore, f₀, f₁, h]

theorem switched_gain_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : Cube ι → ℝ) (hf : IsBoolean f) (sw : Cube ι → Bool)
    (s : κ → Finset ι) (w : κ → ℝ) (A B : Finset κ)
    (hA : ∀ i, i ∉ A → fourierCoeff (fun x => if sw x then 0 else f x) (s i) = 0)
    (hB : ∀ i, i ∉ B → fourierCoeff (fun x => if sw x then f x else 0) (s i) = 0) :
    (∑ i, w i * fourierCoeff f (s i)) ≤
      cubeMean (fun x => |sliceScore sw s w A B x|) := by
  rw [switched_gain_eq f sw s w A B hA hB]
  apply mean_mono
  intro x
  rcases hf x with h | h <;> simp [h, le_abs_self, neg_le_abs]

theorem switched_gain_sq_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : Cube ι → ℝ) (hf : IsBoolean f) (sw : Cube ι → Bool)
    (s : κ → Finset ι) (w : κ → ℝ) (A B : Finset κ)
    (hA : ∀ i, i ∉ A → fourierCoeff (fun x => if sw x then 0 else f x) (s i) = 0)
    (hB : ∀ i, i ∉ B → fourierCoeff (fun x => if sw x then f x else 0) (s i) = 0) :
    (∑ i, w i * fourierCoeff f (s i))^2 ≤
      cubeMean (fun x => (sliceScore sw s w A B x)^2) := by
  classical
  rw [switched_gain_eq f sw s w A B hA hB]
  simp only [mean_as_average]
  refine (average_square _).trans_eq ?_
  apply congrArg average
  funext x
  rcases hf x with h | h <;> simp [h]

/-- Expands either parity slice's second moment into Gram entries. It also
applies to a signed slice multiplier and does not assume independent axes. -/
theorem weighted_gram {ι κ : Type*} [Fintype ι]
    (m : Cube ι → ℝ) (g : κ → Cube ι → ℝ) (w : κ → ℝ) (A : Finset κ) :
    cubeMean (fun x => m x * (∑ i ∈ A, w i * g i x)^2) =
      ∑ i ∈ A, w i * ∑ j ∈ A, w j * cubeMean (fun x => m x * (g i x * g j x)) := by
  have point (x : Cube ι) :
      m x * (∑ i ∈ A, w i * g i x)^2 =
        ∑ i ∈ A, w i * ∑ j ∈ A, w j * (m x * (g i x * g j x)) := by
    rw [pow_two, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp only [point]
  rw [← mean_linear]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mean_linear]

end SwitchedFlat
```
