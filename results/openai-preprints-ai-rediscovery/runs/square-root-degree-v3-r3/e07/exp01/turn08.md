```lean
namespace MixedTree
noncomputable section
open Classical

private theorem kernel {ι : Type*} [Fintype ι] (x y : Cube ι) :
    (∑ u : Finset ι, character u x * character u y) =
      if x = y then (Fintype.card (Cube ι) : ℝ) else 0 := by
  have hp : (Finset.univ : Finset ι).powerset = Finset.univ := by ext; simp
  have e : (∏ i, (sign (x i) * sign (y i) + 1)) =
      ∑ u : Finset ι, character u x * character u y := by
    simp [Finset.prod_add, Finset.prod_mul_distrib, character, hp]
  rw [← e]
  by_cases h : x = y
  · subst y
    have hh (i : ι) : sign (x i) * sign (x i) + 1 = 2 := by
      cases h : x i <;> norm_num [sign, h]
    simp [hh, Cube]
  · rw [if_neg h]
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! hn
      exact h (funext hn)
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    cases e₁ : x i <;> cases e₂ : y i <;> simp_all [sign]

theorem inversion {ι : Type*} [Fintype ι] (g : Cube ι → ℝ) (y : Cube ι) :
    (∑ u : Finset ι, fourierCoeff g u * character u y) = g y := by
  let k := (Fintype.card (Cube ι) : ℝ)⁻¹
  have hn : (Fintype.card (Cube ι) : ℝ) ≠ 0 := by positivity
  calc
    _ = k * ∑ u : Finset ι, ∑ x, g x * (character u x * character u y) := by
      simp only [fourierCoeff, average, k, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    _ = k * ∑ x, g x * ∑ u : Finset ι, character u x * character u y := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = g y := by simp [kernel, mul_ite, k, hn, mul_comm (g y)]

def blockEquiv {ι : Type*} (κ : ι → Type*) :
    Cube (Sigma κ) ≃ ((i : ι) → Cube (κ i)) where
  toFun x i j := x ⟨i,j⟩
  invFun x z := x z.1 z.2
  left_inv _ := rfl
  right_inv _ := rfl

theorem avg_blocks {ι : Type*} [Fintype ι] {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (v : (i : ι) → Cube (κ i) → ℝ) :
    average (fun x : Cube (Sigma κ) => ∏ i, v i (fun j => x ⟨i,j⟩)) =
      ∏ i, average (v i) := by
  let e := blockEquiv κ
  have hcard := Fintype.card_congr e
  have hsum := e.sum_comp (fun y => ∏ i, v i (y i))
  change (Fintype.card (Cube (Sigma κ)) : ℝ)⁻¹ *
    (∑ x : Cube (Sigma κ), ∏ i, v i ((e x) i)) = _
  rw [hsum, hcard, Fintype.card_pi, Nat.cast_prod, ← Fintype.prod_sum]
  simp [average, Finset.prod_mul_distrib]

private theorem avg_sum {α β : Type*} [Fintype α] [Fintype β] (v : β → α → ℝ) :
    average (fun x => ∑ i, v i x) = ∑ i, average (v i) := by
  unfold average
  rw [Finset.sum_comm, Finset.mul_sum]

private theorem avg_scale {α : Type*} [Fintype α] (c : ℝ) (v : α → ℝ) :
    average (fun x => c * v x) = c * average v := by
  unfold average
  rw [← Finset.mul_sum]
  ring

def compose {ι : Type*} {κ : ι → Type*}
    (g : Cube ι → ℝ) (b : (i : ι) → Cube (κ i) → Bool) : Cube (Sigma κ) → ℝ :=
  fun x => g (fun i => b i (fun j => x ⟨i,j⟩))

theorem coeff_compose {ι : Type*} [Fintype ι] {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (g : Cube ι → ℝ) (b : (i : ι) → Cube (κ i) → Bool) (t : (i : ι) → Finset (κ i)) :
    fourierCoeff (compose g b) (Finset.univ.sigma t) =
      ∑ s : Finset ι, fourierCoeff g s * ∏ i,
        fourierCoeff (fun y => if i ∈ s then sign (b i y) else 1) (t i) := by
  let pt (x : Cube (Sigma κ)) (i : ι) := b i (fun j => x ⟨i,j⟩)
  let a (s : Finset ι) (i : ι) (y : Cube (κ i)) : ℝ :=
    if i ∈ s then sign (b i y) else 1
  have hc (s : Finset ι) (x : Cube (Sigma κ)) :
      character s (pt x) * character (Finset.univ.sigma t) x =
        ∏ i, (a s i (fun j => x ⟨i,j⟩) * character (t i) (fun j => x ⟨i,j⟩)) := by
    have h₁ : (∏ i, a s i (fun j => x ⟨i,j⟩)) = character s (pt x) := by
      simp [a, character, pt, Finset.prod_ite_mem]
    rw [Finset.prod_mul_distrib, h₁]
    exact congrArg (character s (pt x) * ·)
      (Finset.prod_sigma Finset.univ t (fun z => sign (x z)))
  calc
    _ = average (fun x => ∑ s : Finset ι, fourierCoeff g s *
          (character s (pt x) * character (Finset.univ.sigma t) x)) := by
      change average (fun x => g (pt x) * character (Finset.univ.sigma t) x) = _
      apply congrArg average
      funext x
      rw [← inversion g (pt x), Finset.sum_mul]
      simp only [mul_assoc]
    _ = ∑ s : Finset ι, fourierCoeff g s * average (fun x : Cube (Sigma κ) =>
          ∏ i, (a s i (fun j => x ⟨i,j⟩) * character (t i) (fun j => x ⟨i,j⟩))) := by
      simp only [hc, avg_sum, avg_scale]
    _ = _ := by
      refine Finset.sum_congr rfl fun s _ => congrArg (fourierCoeff g s * ·) ?_
      exact avg_blocks (fun i y => a s i y * character (t i) y)

theorem coeff_one {ι : Type*} [Fintype ι] (s : Finset ι) :
    fourierCoeff (fun _ : Cube ι => 1) s = if s = ∅ then 1 else 0 := by
  have e (x : Cube ι) : character s x = ∏ i, (if i ∈ s then sign (x i) else 1) := by
    simp [Finset.prod_ite_mem, character]
  have p (i : ι) : (∑ b : Bool, (if i ∈ s then sign b else 1)) =
      if i ∈ s then 0 else (2 : ℝ) := by
    by_cases h : i ∈ s <;> norm_num [h, Fintype.sum_bool, sign]
  simp only [fourierCoeff, average, one_mul, e]
  rw [← Fintype.prod_sum (fun i b => if i ∈ s then sign b else 1)]
  simp_rw [p]
  by_cases h : s = ∅
  · subst s
    simp [Cube]
  · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr h
    rw [if_neg h, Finset.prod_eq_zero (Finset.mem_univ i) (if_pos hi), mul_zero]

end
end MixedTree
```
