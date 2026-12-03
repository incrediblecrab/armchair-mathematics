```lean
namespace WeightedGate
open Classical

private theorem avgEquiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (g : β → ℝ) : average (fun x => g (e x)) = average g := by
  unfold average
  rw [Fintype.card_congr e, e.sum_comp]

private theorem avgAdd {α : Type*} [Fintype α] (f g : α → ℝ) :
    average (fun x => f x + g x) = average f + average g := by
  simp [average, Finset.sum_add_distrib, mul_add]

private theorem avgMul {α : Type*} [Fintype α] (a : ℝ) (g : α → ℝ) :
    average (fun x => a * g x) = a * average g := by
  simp only [average, ← Finset.mul_sum]
  ring

private theorem avgSum {α κ : Type*} [Fintype α] [Fintype κ] (v : κ → α → ℝ) :
    average (fun x => ∑ j, v j x) = ∑ j, average (v j) := by
  simp only [average, ← Finset.mul_sum]
  rw [Finset.sum_comm]

private theorem avgPi {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (g : ∀ i, α i → ℝ) :
    average (fun x : ∀ i, α i => ∏ i, g i (x i)) = ∏ i, average (g i) := by
  simp only [average, Fintype.card_pi, Nat.cast_prod, Finset.prod_mul_distrib,
    Finset.prod_inv_distrib, Fintype.prod_sum]

private theorem charPi {ι : Type*} [Fintype ι] (s : Finset ι) (x : Cube ι) :
    character s x = ∏ i, (if i ∈ s then sign (x i) else 1) := by
  simp [character, ← Finset.prod_filter]

private theorem charAvg {ι : Type*} [Fintype ι] (s : Finset ι) :
    average (character s) = if s = ∅ then 1 else 0 := by
  have hf : character s = fun x : Cube ι => ∏ i, (if i ∈ s then sign (x i) else 1) :=
    funext (charPi s)
  rw [hf, avgPi (fun i (b : Bool) => if i ∈ s then sign b else 1)]
  have he (i : ι) : average (fun b : Bool => if i ∈ s then sign b else 1) =
      if i ∈ s then 0 else 1 := by
    by_cases h : i ∈ s <;> norm_num [h, average, Fintype.sum_bool, sign]
  simp only [he]
  by_cases h : s = ∅
  · simp [h]
  · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr h
    rw [if_neg h, Finset.prod_eq_zero (Finset.mem_univ i) (if_pos hi)]

private def uncurryCube {ι : Type*} (κ : ι → Type*) :
    (∀ i, Cube (κ i)) ≃ Cube (Sigma κ) where
  toFun x p := x p.1 p.2
  invFun x i j := x ⟨i,j⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def slice {ι : Type*} {κ : ι → Type*}
    [∀ i, Fintype (κ i)] (s : Finset (Sigma κ)) (i : ι) : Finset (κ i) :=
  Finset.univ.filter (fun j => (⟨i,j⟩ : Sigma κ) ∈ s)

noncomputable def active {ι : Type*} [Fintype ι] {κ : ι → Type*}
    [∀ i, Fintype (κ i)] (s : Finset (Sigma κ)) : Finset ι :=
  Finset.univ.filter (fun i => slice s i ≠ ∅)

def compose {ι : Type*} {κ : ι → Type*} (f : Cube ι → ℝ)
    (h : ∀ i, Cube (κ i) → Bool) (x : Cube (Sigma κ)) : ℝ :=
  f (fun i => h i (fun j => x ⟨i,j⟩))

private theorem blockChar {ι : Type*} [Fintype ι] {κ : ι → Type*}
    [∀ i, Fintype (κ i)] (s : Finset (Sigma κ)) (x : ∀ i, Cube (κ i)) :
    character s (uncurryCube κ x) = ∏ i, character (slice s i) (x i) := by
  simp [charPi, Fintype.prod_sigma, slice, uncurryCube]

private theorem fiber {ι : Type*} [Fintype ι] (h : Cube ι → Bool)
    (hb : average (fun x => sign (h x)) = 0) (s : Finset ι) (b : Bool) :
    average (fun x => if h x = b then character s x else 0) =
    (1/2 : ℝ) * (if s = ∅ then 1 else
        sign b * fourierCoeff (fun x => sign (h x)) s) := by
  have hp (x : Cube ι) : (if h x = b then character s x else 0) =
      (1/2 : ℝ) * (character s x + sign b * (sign (h x) * character s x)) := by
    cases b <;> cases hv : h x <;> simp [sign] <;> ring
  simp only [hp, avgMul, avgAdd, charAvg]
  by_cases hs : s = ∅
  · subst s
    simp [fourierCoeff, character, hb]
  · simp [hs, fourierCoeff]

private theorem disintegrate {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (f : Cube ι → ℝ) (h : ∀ i, α i → Bool) (g : ∀ i, α i → ℝ) :
    average (fun x : ∀ i, α i => f (fun i => h i (x i)) * ∏ i, g i (x i)) =
    ∑ y : Cube ι, f y * ∏ i, average (fun v => if h i v = y i then g i v else 0) := by
  calc
    _ = average (fun x : ∀ i, α i => ∑ y : Cube ι, f y *
        ∏ i, if h i (x i) = y i then g i (x i) else 0) := by
      apply congrArg average
      funext x
      rw [Finset.sum_eq_single (fun i => h i (x i))]
      · simp
      · intro b _ hn
        have hh : ¬∀ i, h i (x i) = b i := fun hi => hn (funext hi).symm
        simp [Fintype.prod_ite_zero, hh]
      · simp
    _ = _ := by
      rw [avgSum]
      apply Finset.sum_congr rfl
      intro y _
      rw [avgMul]
      exact congrArg (fun z => f y * z)
        (avgPi (fun i v => if h i v = y i then g i v else 0))

theorem coeff_compose {ι : Type*} [Fintype ι] {κ : ι → Type*}
    [∀ i, Fintype (κ i)] (f : Cube ι → ℝ) (h : ∀ i, Cube (κ i) → Bool)
    (hb : ∀ i, average (fun x => sign (h i x)) = 0) (s : Finset (Sigma κ)) :
    fourierCoeff (compose f h) s = fourierCoeff f (active s) *
      ∏ i, if slice s i = ∅ then 1 else fourierCoeff (fun x => sign (h i x)) (slice s i) := by
  let c := ∏ i, if slice s i = ∅ then (1:ℝ) else fourierCoeff (fun x => sign (h i x)) (slice s i)
  have he (y : Cube ι) (i : ι) :
      average (fun v => if h i v = y i then character (slice s i) v else 0) =
      ((1/2 : ℝ) * (if i ∈ active s then sign (y i) else 1)) *
        (if slice s i = ∅ then 1 else fourierCoeff (fun v => sign (h i v)) (slice s i)) := by
    rw [fiber _ (hb i)]
    by_cases hs : slice s i = ∅ <;> simp [active, hs] <;> ring
  have mass : (1/2 : ℝ)^(Fintype.card ι) = (Fintype.card (Cube ι) : ℝ)⁻¹ := by
    simp [Cube, Fintype.card_fun, one_div]
  calc
    _ = average (fun x : ∀ i, Cube (κ i) => compose f h (uncurryCube κ x) *
          character s (uncurryCube κ x)) :=
      (avgEquiv (uncurryCube κ) (fun x => compose f h x * character s x)).symm
    _ = average (fun x : ∀ i, Cube (κ i) => f (fun i => h i (x i)) *
          ∏ i, character (slice s i) (x i)) := by simp only [blockChar]; rfl
    _ = ∑ y : Cube ι, f y *
          ∏ i, average (fun v => if h i v = y i then character (slice s i) v else 0) :=
      disintegrate f h (fun i => character (slice s i))
    _ = ∑ y : Cube ι, ((Fintype.card (Cube ι) : ℝ)⁻¹ * (f y * character (active s) y)) * c := by
      apply Finset.sum_congr rfl
      intro y _
      simp only [he, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        mass, ← charPi, c]
      ring
    _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum]; rfl

end WeightedGate
```
