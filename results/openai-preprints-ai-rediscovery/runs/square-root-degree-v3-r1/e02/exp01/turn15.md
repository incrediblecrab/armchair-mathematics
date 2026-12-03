```lean
private theorem wg_avg_congr {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (g : β → ℝ) : average (fun x => g (e x)) = average g := by
  classical
  unfold average
  rw [Fintype.card_congr e, e.sum_comp]

private theorem wg_avg_add {α : Type*} [Fintype α] (f g : α → ℝ) :
    average (fun x => f x + g x) = average f + average g := by
  simp [average, Finset.sum_add_distrib, mul_add]

private theorem wg_avg_smul {α : Type*} [Fintype α] (a : ℝ) (g : α → ℝ) :
    average (fun x => a * g x) = a * average g := by
  simp only [average, ← Finset.mul_sum]
  ring

private theorem wg_avg_sum {α κ : Type*} [Fintype α] [Fintype κ] (v : κ → α → ℝ) :
    average (fun x => ∑ j, v j x) = ∑ j, average (v j) := by
  classical
  simp only [average, ← Finset.mul_sum]
  rw [Finset.sum_comm]

private theorem wg_avg_pi {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (g : ∀ i, α i → ℝ) :
    average (fun x : ∀ i, α i => ∏ i, g i (x i)) = ∏ i, average (g i) := by
  classical
  simp only [average, Fintype.card_pi, Nat.cast_prod, Finset.prod_mul_distrib,
    Finset.prod_inv_distrib, Fintype.prod_sum]

private theorem wg_character_pi {ι : Type*} [Fintype ι] (s : Finset ι) (x : Cube ι) :
    character s x = ∏ i, (if i ∈ s then sign (x i) else 1) := by
  classical
  simp [character, ← Finset.prod_filter]

private theorem wg_char_avg {ι : Type*} [Fintype ι] (s : Finset ι) :
    average (character s) = if s = ∅ then 1 else 0 := by
  classical
  have hf : character s = fun x : Cube ι => ∏ i, (if i ∈ s then sign (x i) else 1) :=
    funext (wg_character_pi s)
  rw [hf, wg_avg_pi (fun i (b : Bool) => if i ∈ s then sign b else 1)]
  have he (i : ι) : average (fun b : Bool => if i ∈ s then sign b else 1) =
      if i ∈ s then 0 else 1 := by
    by_cases h : i ∈ s <;> norm_num [h, average, Fintype.sum_bool, sign]
  simp only [he]
  by_cases h : s = ∅
  · simp [h]
  · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr h
    rw [if_neg h, Finset.prod_eq_zero (Finset.mem_univ i) (if_pos hi)]

private def wgUncurry {ι : Type*} (κ : ι → Type*) :
    (∀ i, Cube (κ i)) ≃ Cube (Sigma κ) where
  toFun x p := x p.1 p.2
  invFun x i j := x ⟨i,j⟩
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable def wgSlice {ι : Type*} {κ : ι → Type*}
    [∀ i, Fintype (κ i)] (s : Finset (Sigma κ)) (i : ι) : Finset (κ i) := by
  classical exact Finset.univ.filter (fun j => (⟨i,j⟩ : Sigma κ) ∈ s)

private theorem wg_block_character {ι : Type*} [Fintype ι] {κ : ι → Type*}
    [∀ i, Fintype (κ i)] (s : Finset (Sigma κ)) (x : ∀ i, Cube (κ i)) :
    character s (wgUncurry κ x) = ∏ i, character (wgSlice s i) (x i) := by
  classical
  simp only [wg_character_pi, Fintype.prod_sigma]
  simp [wgSlice, wgUncurry]

private theorem wg_fiber {ι : Type*} [Fintype ι] (h : Cube ι → Bool)
    (hb : average (fun x => sign (h x)) = 0) (s : Finset ι) (b : Bool) :
    average (fun x => if h x = b then character s x else 0) =
    (1/2 : ℝ) * (if s = ∅ then 1 else
        sign b * fourierCoeff (fun x => sign (h x)) s) := by
  classical
  have hp (x : Cube ι) : (if h x = b then character s x else 0) =
      (1/2 : ℝ) * (character s x + sign b * (sign (h x) * character s x)) := by
    cases b <;> cases hv : h x <;> simp [hv, sign] <;> ring
  simp only [hp, wg_avg_smul, wg_avg_add, wg_char_avg, ← fourierCoeff]
  by_cases hs : s = ∅
  · subst s
    simp [fourierCoeff, character, hb]
  · simp [hs]

#check Finset.prod_inv_distrib
#check Fintype.prod_sum
#check Fintype.prod_sigma
#check Finset.prod_ite
#check Fintype.prod_ite_zero
#check Finset.prod_eq_zero
#check Equiv.sum_comp
#check Finset.card_sigma
#check Fintype.card_congr
```
