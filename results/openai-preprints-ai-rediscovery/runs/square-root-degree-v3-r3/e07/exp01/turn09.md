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
  calc
    _ = k * ∑ u : Finset ι, ∑ x, g x * (character u x * character u y) := by
      simp only [fourierCoeff, average, k, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    _ = k * ∑ x, g x * ∑ u : Finset ι, character u x * character u y := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = g y := by simp [kernel, mul_ite, k, mul_comm (g y)]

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

private theorem coeff_one {ι : Type*} [Fintype ι] (s : Finset ι) :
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
    have hz : (∏ j : ι, if j ∈ s then (0 : ℝ) else 2) = 0 :=
      Finset.prod_eq_zero (f := fun j : ι => if j ∈ s then (0 : ℝ) else 2)
        (Finset.mem_univ i) (if_pos hi)
    rw [if_neg h, hz, mul_zero]

section
variable {ι : Type*} [Fintype ι] {κ : ι → Type*} [∀ i, Fintype (κ i)]
variable (g : Cube ι → ℝ) (b : (i : ι) → Cube (κ i) → Bool)

def branch (b : (i : ι) → Cube (κ i) → Bool) (s : Finset ι) (i : ι) (y : Cube (κ i)) : ℝ :=
  if i ∈ s then sign (b i y) else 1

private theorem char_split (s : Finset ι) (t : (i : ι) → Finset (κ i)) (x : Cube (Sigma κ)) :
    character s (fun i => b i (fun j => x ⟨i,j⟩)) * character (Finset.univ.sigma t) x =
      ∏ i, (branch b s i (fun j => x ⟨i,j⟩) * character (t i) (fun j => x ⟨i,j⟩)) := by
  rw [Finset.prod_mul_distrib]
  congr 1
  · simp [branch, Finset.prod_ite_mem, character]
  · exact Finset.prod_sigma Finset.univ t (fun z => sign (x z))

set_option maxHeartbeats 2000000 in
theorem coeff_compose (t : (i : ι) → Finset (κ i)) :
    fourierCoeff (compose g b) (Finset.univ.sigma t) =
      ∑ s : Finset ι, fourierCoeff g s * ∏ i,
        (if i ∈ s then fourierCoeff (fun y => sign (b i y)) (t i)
         else if t i = ∅ then 1 else 0) := by
  let v (s : Finset ι) (i : ι) (y : Cube (κ i)) := branch b s i y * character (t i) y
  let w (s : Finset ι) (x : Cube (Sigma κ)) := ∏ i, v s i (fun j => x ⟨i,j⟩)
  have he (x : Cube (Sigma κ)) :
      compose g b x * character (Finset.univ.sigma t) x =
        ∑ s : Finset ι, fourierCoeff g s * w s x := by
    unfold compose
    rw [← inversion g (fun i => b i (fun j => x ⟨i,j⟩)), Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ => by
      rw [mul_assoc, char_split b s t x]
  have hm (s : Finset ι) : average (w s) = ∏ i, average (v s i) := avg_blocks (v s)
  have hc (s : Finset ι) (i : ι) : average (v s i) =
      (if i ∈ s then fourierCoeff (fun y => sign (b i y)) (t i)
       else if t i = ∅ then 1 else 0) := by
    change fourierCoeff (branch b s i) (t i) = _
    by_cases h : i ∈ s <;> simp [branch, h, coeff_one]
  rw [fourierCoeff]
  simp only [he, avg_sum, avg_scale, hm, hc]

def fibers (u : Finset (Sigma κ)) (i : ι) : Finset (κ i) :=
  Finset.univ.filter (fun j => Sigma.mk i j ∈ u)

theorem sigma_fibers (u : Finset (Sigma κ)) : Finset.univ.sigma (fibers u) = u := by
  ext ⟨i,j⟩
  simp [fibers]

def weightedDegree (d : ι → ℕ) : ℕ :=
  (Finset.univ.filter (fun s : Finset ι => fourierCoeff g s ≠ 0)).sup (fun s => ∑ i ∈ s, d i)

theorem degree_compose_le :
    fourierDegree (compose g b) ≤ weightedDegree g (fun i => fourierDegree (fun y => sign (b i y))) := by
  unfold fourierDegree
  apply Finset.sup_le
  intro u hu
  have hn := (Finset.mem_filter.mp hu).2
  let t := fibers u
  have he : Finset.univ.sigma t = u := sigma_fibers u
  rw [← he, coeff_compose] at hn
  obtain ⟨s, _, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  have h₁ := (mul_ne_zero_iff.mp hs).1
  have h₂ := (mul_ne_zero_iff.mp hs).2
  have hterm (i : ι) := (Finset.prod_ne_zero_iff.mp h₂) i (Finset.mem_univ i)
  calc
    u.card = ∑ i, (t i).card := by rw [← he, Finset.card_sigma]
    _ ≤ ∑ i, (if i ∈ s then fourierDegree (fun y => sign (b i y)) else 0) := by
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hi : i ∈ s
      · rw [if_pos hi]
        by_contra! H
        exact hterm i (by simp [hi, feedback_coeff_zero _ _ H])
      · rw [if_neg hi]
        by_cases ht : t i = ∅
        · simp [ht]
        · exact False.elim (hterm i (by simp [hi, ht]))
    _ = ∑ i ∈ s, fourierDegree (fun y => sign (b i y)) := by simp [Finset.sum_ite_mem]
    _ ≤ _ := Finset.le_sup (f := fun z : Finset ι => ∑ i ∈ z, fourierDegree (fun y => sign (b i y)))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₁⟩)

end
end
end MixedTree
```
