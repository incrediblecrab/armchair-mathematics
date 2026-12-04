```lean
namespace RandomGauge

set_option maxHeartbeats 1600000

variable {ι κ σ : Type*} [Fintype ι] [Fintype κ] [Fintype σ]

noncomputable def gate (a : Finset ι → ℝ) (x : Cube ι) : ℝ :=
  ∑ t, a t * character t x

noncomputable def plug (a : Finset ι → ℝ) (g : ι → Cube κ → ℝ)
    (x : Cube (ι × κ)) : ℝ :=
  ∑ t, a t * ∏ i ∈ t, g i (fun j => x (i,j))

def fiber [DecidableEq ι] [DecidableEq κ] (s : Finset (ι × κ)) (i : ι) :
    Finset κ := Finset.univ.filter (fun j => (i,j) ∈ s)

private theorem coeff_average {α : Type*} [Fintype α] [Fintype (Cube α)]
    (v : Cube α → ℝ) (s : Finset α) :
    fourierCoeff v s = average (fun x => v x * character s x) := by
  unfold fourierCoeff
  exact congrArg (fun I : Fintype (Cube α) =>
    @average (Cube α) I (fun x => v x * character s x)) (Subsingleton.elim _ _)

private theorem av_const {α : Type*} [Fintype α] [Nonempty α] (c : ℝ) :
    average (fun _ : α => c) = c := by
  have hc : (Fintype.card α : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card α).ne'
  simp [average, hc]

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

private theorem av_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (v : β → ℝ) :
    average (fun x => v (e x)) = average v := by
  simp only [average, Fintype.card_congr e, e.sum_comp]

private theorem av_indep {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    (v : α → β → ℝ) :
    average (fun x : α → β => ∏ i, v i (x i)) = ∏ i, average (v i) := by
  simp [average, Fintype.card_pi, Finset.prod_mul_distrib, Fintype.prod_sum, inv_pow]

private theorem av_rows [DecidableEq ι] [DecidableEq κ] (v : ι → Cube κ → ℝ) :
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
    · simpa only [V, if_pos hi] using (coeff_average (g i) (fiber s i)).symm
    · simp [V, hi, av_char]
  rw [coeff_average (plug a g) s]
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

private theorem mirror_coeff (v : Cube κ → ℝ) (s : Finset κ) :
    fourierCoeff (dual v true) s = -((-1 : ℝ)^s.card) * fourierCoeff v s := by
  classical
  let H (x : Cube κ) := dual v true x * character s x
  have pt (x : Cube κ) :
      H (mirror κ x) = -((-1 : ℝ)^s.card) * (v x * character s x) := by
    have hs (j : κ) : sign (mirror κ x j) = (-1 : ℝ) * sign (x j) := by
      change sign (!(x j)) = _
      cases h : x j <;> norm_num [sign]
    have ch : character s (mirror κ x) = (-1 : ℝ)^s.card * character s x := by
      simp only [character, hs, Finset.prod_mul_distrib, Finset.prod_const]
    change -v (mirror κ (mirror κ x)) * character s (mirror κ x) = _
    rw [ch, show mirror κ (mirror κ x) = x from (mirror κ).left_inv x]
    ring
  calc
    _ = average H := coeff_average _ _
    _ = average (fun x => H (mirror κ x)) := (av_equiv (mirror κ) H).symm
    _ = _ := by
      rw [coeff_average v s]
      simp only [pt, av_scale]

private theorem dual_center (v : Cube κ → ℝ) :
    average (fun b => fourierCoeff (dual v b) ∅) = 0 := by
  simp [average, Fintype.sum_bool, mirror_coeff, show dual v false = v from rfl]

private theorem dual_first (v : Cube κ → ℝ) (j : κ) :
    average (fun b => fourierCoeff (dual v b) {j}) = fourierCoeff v {j} := by
  have h (b : Bool) : fourierCoeff (dual v b) {j} = fourierCoeff v {j} := by
    cases b
    · rfl
    · simp [mirror_coeff]
  simp only [h, av_const]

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

private theorem mask_nat {α : Type*} [Fintype α] [DecidableEq α]
    (u : Finset α) (e : ℕ) :
    (∑ i, if i ∈ u then e else 0) = u.card * e := by
  calc
    _ = ∑ i ∈ u, if i ∈ u then e else 0 := by
      symm
      exact Finset.sum_subset (Finset.subset_univ u) (fun _ _ hi => if_neg hi)
    _ = ∑ _i ∈ u, e := Finset.sum_congr rfl (fun _ hi => if_pos hi)
    _ = _ := by simp

private theorem card_fibers [DecidableEq ι] [DecidableEq κ] (s : Finset (ι × κ)) :
    s.card = ∑ i, (fiber s i).card := by
  calc
    s.card = ∑ p : ι × κ, if p ∈ s then (1 : ℕ) else 0 := by
      simpa using (mask_nat s 1).symm
    _ = ∑ i, ∑ j, if j ∈ fiber s i then (1 : ℕ) else 0 := by
      rw [Fintype.sum_prod_type]
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and]
    _ = _ := by simp only [mask_nat, mul_one]

theorem degree_plug (a : Finset ι → ℝ) (g : ι → Cube κ → ℝ) (d e : ℕ)
    (ha : ∀ t, a t ≠ 0 → t.card ≤ d)
    (hg : ∀ i u, fourierCoeff (g i) u ≠ 0 → u.card ≤ e) :
    fourierDegree (plug a g) ≤ d * e := by
  classical
  unfold fourierDegree
  apply Finset.sup_le
  intro s hs
  by_contra! bad
  apply (Finset.mem_filter.mp hs).2
  rw [coeff_plug]
  apply Finset.sum_eq_zero
  intro t _
  by_cases hz : a t = 0
  · simp [hz]
  apply mul_eq_zero.mpr
  right
  by_contra hp
  have bound (i : ι) : (fiber s i).card ≤ if i ∈ t then e else 0 := by
    by_cases hi : i ∈ t
    · rw [if_pos hi]
      apply hg
      intro h0
      apply hp
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [hi, h0]
    · by_cases hf : fiber s i = ∅
      · simp [hf]
      · exfalso
        apply hp
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        simp [hi, hf]
  exact (not_le_of_gt bad) (calc
    s.card = ∑ i, (fiber s i).card := card_fibers s
    _ ≤ ∑ i, if i ∈ t then e else 0 := Finset.sum_le_sum (fun i _ => bound i)
    _ = t.card * e := mask_nat t e
    _ ≤ d * e := Nat.mul_le_mul_right e (ha t hz))

theorem plug_boolean (a : Finset ι → ℝ) (g : ι → Cube κ → ℝ)
    (ha : IsBoolean (gate a)) (hg : ∀ i, IsBoolean (g i)) :
    IsBoolean (plug a g) := by
  classical
  intro x
  let y : Cube ι := fun i => decide (g i (fun j => x (i,j)) = -1)
  have hy (i : ι) : sign (y i) = g i (fun j => x (i,j)) := by
    rcases hg i (fun j => x (i,j)) with h | h <;> norm_num [y, sign, h]
  have he : plug a g x = gate a y := by simp only [plug, gate, character, hy]
  rw [he]
  exact ha y

theorem support_card (v : Cube κ → ℝ) (s : Finset κ) (hs : fourierCoeff v s ≠ 0) :
    s.card ≤ fourierDegree v := by
  classical
  unfold fourierDegree
  apply Finset.le_sup
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩

/-- Neither input gate needs to be balanced; the degree bound pays for no gauge bits. -/
theorem amplify_step (a : Finset ι → ℝ) (d : ℕ) (v : Cube κ → ℝ)
    (ha : IsBoolean (gate a)) (hd : ∀ t, a t ≠ 0 → t.card ≤ d)
    (hv : IsBoolean v) :
    ∃ w : Cube (ι × κ) → ℝ, IsBoolean w ∧ fourierDegree w ≤ d * fourierDegree v ∧
      (∑ i, a {i}) * singletonSum v ≤ singletonSum w := by
  obtain ⟨r, hr⟩ := exists_gauge_product a v
  refine ⟨plug a (fun i => dual v (r i)),
    plug_boolean _ _ ha (fun i => dual_boolean hv (r i)), ?_, hr⟩
  apply degree_plug _ _ _ _ hd
  intro i s hs
  apply support_card
  intro hz
  apply hs
  cases hb : r i with
  | false => exact hz
  | true => rw [mirror_coeff, hz, mul_zero]

end RandomGauge
```
