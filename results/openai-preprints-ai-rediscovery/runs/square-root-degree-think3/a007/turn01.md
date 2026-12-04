```lean
namespace RandomGauge

variable {ι κ σ : Type*} [Fintype ι] [Fintype κ] [Fintype σ]

noncomputable def plug (a : Finset ι → ℝ) (g : ι → Cube κ → ℝ)
    (x : Cube (ι × κ)) : ℝ :=
  ∑ t, a t * ∏ i ∈ t, g i (fun j => x (i,j))

def fiber [DecidableEq ι] [DecidableEq κ] (s : Finset (ι × κ)) (i : ι) :
    Finset κ := Finset.univ.filter (fun j => (i,j) ∈ s)

private theorem av_const {α : Type*} [Fintype α] [Nonempty α] (c : ℝ) :
    average (fun _ : α => c) = c := by
  have hc : (Fintype.card α : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card α).ne'
  simp [average, ← mul_assoc, hc]

private theorem av_sum {α β : Type*} [Fintype α] [Fintype β]
    (v : β → α → ℝ) :
    average (fun x => ∑ i, v i x) = ∑ i, average (v i) := by
  classical
  unfold average
  rw [Finset.sum_comm, Finset.mul_sum]

private theorem av_scale {α : Type*} [Fintype α] (c : ℝ) (v : α → ℝ) :
    average (fun x => c * v x) = c * average v := by
  unfold average
  rw [← Finset.mul_sum]
  ring

private theorem av_neg {α : Type*} [Fintype α] (v : α → ℝ) :
    average (fun x => -v x) = -average v := by
  simp [average]

private theorem av_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (v : β → ℝ) :
    average (fun x => v (e x)) = average v := by
  simp only [average, Fintype.card_congr e, e.sum_comp]

private theorem av_indep {α β : Type*} [Fintype α] [Fintype β]
    (v : α → β → ℝ) :
    average (fun x : α → β => ∏ i, v i (x i)) = ∏ i, average (v i) := by
  classical
  simp [average, Fintype.card_pi, Finset.prod_mul_distrib, Fintype.prod_sum, inv_pow]

private theorem av_rows (v : ι → Cube κ → ℝ) :
    average (fun x : Cube (ι × κ) => ∏ i, v i (fun j => x (i,j))) =
      ∏ i, average (v i) := by
  let e : Cube (ι × κ) ≃ (ι → Cube κ) :=
    { toFun := fun x i j => x (i,j)
      invFun := fun y p => y p.1 p.2
      left_inv := fun x => by funext p; cases p; rfl
      right_inv := fun _ => rfl }
  exact (av_equiv e (fun y => ∏ i, v i (y i))).trans (av_indep v)

private theorem prod_mask {α : Type*} [Fintype α] [DecidableEq α]
    (s : Finset α) (h : α → ℝ) :
    (∏ i, if i ∈ s then h i else 1) = ∏ i ∈ s, h i := by
  calc
    _ = ∏ i ∈ s, (if i ∈ s then h i else 1) := by
      symm
      exact Finset.prod_subset (Finset.subset_univ s) (fun _ _ hi => if_neg hi)
    _ = _ := Finset.prod_congr rfl (fun _ hi => if_pos hi)

private theorem char_rows [DecidableEq ι] [DecidableEq κ]
    (s : Finset (ι × κ)) (x : Cube (ι × κ)) :
    character s x = ∏ i, character (fiber s i) (fun j => x (i,j)) := by
  calc
    _ = ∏ p : ι × κ, if p ∈ s then sign (x p) else 1 :=
      (prod_mask s (fun p => sign (x p))).symm
    _ = ∏ i, ∏ j, if (i,j) ∈ s then sign (x (i,j)) else 1 := by
      rw [Fintype.prod_prod_type]
    _ = _ := by
      apply Finset.prod_congr rfl
      intro i _
      simpa only [fiber, Finset.mem_filter, Finset.mem_univ, true_and, character]
        using prod_mask (fiber s i) (fun j => sign (x (i,j)))

private theorem av_char [DecidableEq κ] (s : Finset κ) :
    average (fun x : Cube κ => character s x) = if s = ∅ then 1 else 0 := by
  have h := CylinderCharge.density_character (fun _ : κ => (0 : ℝ)) s
  by_cases hs : s = ∅
  · subst s
    simpa [CylinderCharge.density] using h
  · obtain ⟨j,hj⟩ := Finset.nonempty_iff_ne_empty.mpr hs
    have hz : (∏ _j ∈ s, (0 : ℝ)) = 0 := Finset.prod_eq_zero hj rfl
    simpa [CylinderCharge.density, hs, hz] using h

theorem coeff_plug [DecidableEq ι] [DecidableEq κ]
    (a : Finset ι → ℝ) (g : ι → Cube κ → ℝ) (s : Finset (ι × κ)) :
    fourierCoeff (plug a g) s =
      ∑ t, a t * ∏ i, if i ∈ t then fourierCoeff (g i) (fiber s i)
        else if fiber s i = ∅ then 1 else 0 := by
  let V (t : Finset ι) (i : ι) (y : Cube κ) :=
    (if i ∈ t then g i y else 1) * character (fiber s i) y
  have point (x : Cube (ι × κ)) :
      plug a g x * character s x =
        ∑ t, a t * ∏ i, V t i (fun j => x (i,j)) := by
    rw [plug, Finset.sum_mul, char_rows]
    apply Finset.sum_congr rfl
    intro t _
    simp only [V, Finset.prod_mul_distrib, prod_mask, mul_assoc]
  have row (t : Finset ι) (i : ι) : average (V t i) =
      if i ∈ t then fourierCoeff (g i) (fiber s i)
      else if fiber s i = ∅ then 1 else 0 := by
    by_cases hi : i ∈ t
    · simp [V, hi, fourierCoeff]
    · simp [V, hi, av_char]
  change average (fun x => plug a g x * character s x) = _
  simp only [point, av_sum, av_scale, av_rows, row]

theorem sampled_coeff [Nonempty σ] [DecidableEq ι] [DecidableEq κ]
    (a : Finset ι → ℝ) (g : ι → σ → Cube κ → ℝ) (s : Finset (ι × κ)) :
    average (fun r : ι → σ => fourierCoeff (plug a (fun i => g i (r i))) s) =
      ∑ t, a t * ∏ i, if i ∈ t then average (fun e => fourierCoeff (g i e) (fiber s i))
        else if fiber s i = ∅ then 1 else 0 := by
  let V (t : Finset ι) (i : ι) (e : σ) :=
    if i ∈ t then fourierCoeff (g i e) (fiber s i)
    else if fiber s i = ∅ then 1 else 0
  have h (r : ι → σ) : fourierCoeff (plug a (fun i => g i (r i))) s =
      ∑ t, a t * ∏ i, V t i (r i) := coeff_plug _ _ _
  have row (t : Finset ι) (i : ι) : average (V t i) =
      if i ∈ t then average (fun e => fourierCoeff (g i e) (fiber s i))
      else if fiber s i = ∅ then 1 else 0 := by
    by_cases hi : i ∈ t <;> simp [V, hi, av_const]
  simp only [h, av_sum, av_scale, av_indep, row]

private theorem fiber_single [DecidableEq ι] [DecidableEq κ] (i k : ι) (j : κ) :
    fiber {(i,j)} k = if k = i then {j} else ∅ := by
  by_cases hk : k = i <;> ext l <;> simp [fiber, hk]

theorem centered_singleton [Nonempty σ] [DecidableEq ι] [DecidableEq κ]
    (a : Finset ι → ℝ) (g : ι → σ → Cube κ → ℝ)
    (center : ∀ i, average (fun e => fourierCoeff (g i e) ∅) = 0)
    (i : ι) (j : κ) :
    average (fun r : ι → σ => fourierCoeff (plug a (fun k => g k (r k))) {(i,j)}) =
      a {i} * average (fun e => fourierCoeff (g i e) {j}) := by
  rw [sampled_coeff, Finset.sum_eq_single ({i} : Finset ι)]
  · rw [Finset.prod_eq_single i]
    · simp [fiber_single]
    · intro k _ hki
      simp [fiber_single, hki]
    · simp
  · intro t _ ht
    apply mul_eq_zero.mpr
    right
    by_cases hi : i ∈ t
    · have hns : ¬ t ⊆ {i} := fun h =>
        ht (Finset.Subset.antisymm h (Finset.singleton_subset_iff.mpr hi))
      obtain ⟨k,hk,hki⟩ := Finset.not_subset.mp hns
      have hne : k ≠ i := by simpa using hki
      apply Finset.prod_eq_zero (Finset.mem_univ k)
      simp [hk, fiber_single, hne, center]
    · apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [hi, fiber_single]
  · simp

private def mirror (α : Type*) : Cube α ≃ Cube α :=
  { toFun := fun x j => !(x j)
    invFun := fun x j => !(x j)
    left_inv := fun x => by funext j; simp
    right_inv := fun x => by funext j; simp }

def dual (v : Cube κ → ℝ) : Bool → Cube κ → ℝ
  | false => v
  | true => fun x => -v (mirror κ x)

theorem dual_boolean {v : Cube κ → ℝ} (hv : IsBoolean v) (b : Bool) :
    IsBoolean (dual v b) := by
  cases b
  · exact hv
  · intro x
    rcases hv (mirror κ x) with h | h <;> simp [dual, h]

private theorem dual_center (v : Cube κ → ℝ) :
    average (fun b => fourierCoeff (dual v b) ∅) = 0 := by
  have ht : fourierCoeff (dual v true) ∅ = -fourierCoeff v ∅ := by
    simp only [fourierCoeff, character, Finset.prod_empty, mul_one, dual, av_neg,
      av_equiv (mirror κ) v]
  simp only [average, Fintype.sum_bool, ht, show dual v false = v from rfl,
    neg_add_cancel, add_neg_cancel, mul_zero]

private theorem dual_first (v : Cube κ → ℝ) (j : κ) :
    average (fun b => fourierCoeff (dual v b) {j}) = fourierCoeff v {j} := by
  have sn (b : Bool) : sign (!b) = -sign b := by cases b <;> norm_num [sign]
  have h (b : Bool) : fourierCoeff (dual v b) {j} = fourierCoeff v {j} := by
    cases b
    · rfl
    · calc
        _ = average (fun x => v (mirror κ x) * sign (mirror κ x j)) := by
          simp only [fourierCoeff, character, Finset.prod_singleton, dual]
          apply congrArg average
          funext x
          change -v (mirror κ x) * sign (x j) = v (mirror κ x) * sign (!(x j))
          rw [sn]
          ring
        _ = _ := by
          simpa only [fourierCoeff, character, Finset.prod_singleton] using
            av_equiv (mirror κ) (fun x => v x * sign (x j))
  simp only [h, av_const]

/-- An unbalanced inner gate incurs no singleton loss: one deterministic choice of
the gauges attains the product. The gauges are fixed constants, not extra inputs. -/
theorem exists_gauge_product (a : Finset ι → ℝ) (v : Cube κ → ℝ) :
    ∃ r : Cube ι, (∑ i, a {i}) * singletonSum v ≤
      singletonSum (plug a (fun i => dual v (r i))) := by
  classical
  let L (r : Cube ι) := singletonSum (plug a (fun i => dual v (r i)))
  have eq : average L = (∑ i, a {i}) * singletonSum v := by
    calc
      _ = ∑ p : ι × κ, average (fun r : Cube ι =>
            fourierCoeff (plug a (fun i => dual v (r i))) {p}) :=
        av_sum (fun p (r : Cube ι) => fourierCoeff (plug a (fun i => dual v (r i))) {p})
      _ = ∑ p : ι × κ, a {p.1} * fourierCoeff v {p.2} := by
        apply Finset.sum_congr rfl
        rintro ⟨i,j⟩ _
        simpa only [dual_first] using
          centered_singleton a (fun _ : ι => dual v) (fun _ => dual_center v) i j
      _ = _ := by
        rw [Fintype.sum_prod_type]
        simp only [← Finset.mul_sum, ← Finset.sum_mul, singletonSum]
  obtain ⟨r, _, hr⟩ := Finset.exists_max_image Finset.univ L Finset.univ_nonempty
  refine ⟨r, ?_⟩
  change (∑ i, a {i}) * singletonSum v ≤ L r
  rw [← eq]
  calc
    average L ≤ average (fun _ : Cube ι => L r) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun x _ => hr x (Finset.mem_univ x)))
        (by positivity)
    _ = L r := av_const _

end RandomGauge
```
