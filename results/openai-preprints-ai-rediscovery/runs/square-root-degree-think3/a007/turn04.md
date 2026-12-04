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
  simp [average, Fintype.card_pi, Finset.prod_mul_distrib, Fintype.prod_sum]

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
  simp [average, mirror_coeff, show dual v false = v from rfl]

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
      apply hg i (fiber s i)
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

theorem gate_inversion (f : Cube ι → ℝ) : gate (fourierCoeff f) = f := by
  classical
  let c : ℝ := Fintype.card (Cube ι)
  have hc : c ≠ 0 := by
    dsimp only [c]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Cube ι)).ne'
  have kernel (y x : Cube ι) : (∑ s : Finset ι, character s y * character s x) =
      if y = x then c else 0 := by
    calc
      _ = ∑ s : Finset ι, ∏ i ∈ s, (sign (y i) * sign (x i)) := by
        simp only [character, Finset.prod_mul_distrib]
      _ = ∏ i, (1 + sign (y i) * sign (x i)) := by
        rw [Finset.prod_one_add] <;> simp
      _ = _ := by
        split_ifs with h
        · subst y
          have bit (b : Bool) : 1 + sign b * sign b = 2 := by
            cases b <;> norm_num [sign]
          simp [bit, c, Cube, Fintype.card_pi]
        · obtain ⟨i,hi⟩ : ∃ i, y i ≠ x i := by
            by_contra! H
            exact h (funext H)
          apply Finset.prod_eq_zero (Finset.mem_univ i)
          cases hy : y i <;> cases hx : x i <;> simp_all [sign]
  funext x
  calc
    gate (fourierCoeff f) x =
        ∑ s, (c⁻¹ * ∑ y, f y * character s y) * character s x := by
          simp only [gate, coeff_average, average, c]
    _ = c⁻¹ * (∑ y, f y * (∑ s, character s y * character s x)) := by
      simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    _ = f x := by
      simp [kernel, mul_ite, mul_comm, hc]

private def cubes (e : ι ≃ κ) : Cube κ ≃ Cube ι :=
  { toFun := fun x i => x (e i)
    invFun := fun y j => y (e.symm j)
    left_inv := fun x => by funext j; simp
    right_inv := fun y => by funext i; simp }

private theorem rename_coeff (e : ι ≃ κ) (f : Cube ι → ℝ) (s : Finset ι) :
    fourierCoeff (fun x => f (cubes e x)) (s.map e.toEmbedding) = fourierCoeff f s := by
  classical
  rw [coeff_average, coeff_average]
  have ch (x : Cube κ) : character (s.map e.toEmbedding) x = character s (cubes e x) := by
    simp [character, cubes]
  simp only [ch]
  exact av_equiv (cubes e) (fun y => f y * character s y)

private theorem finite_copy (v : Cube ι → ℝ) (hv : IsBoolean v) :
    ∃ n : ℕ, ∃ w : Cube (Fin n) → ℝ, IsBoolean w ∧ singletonSum w = singletonSum v ∧
      fourierDegree w ≤ fourierDegree v := by
  classical
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let w (x : Cube (Fin (Fintype.card ι))) := v (cubes e x)
  have co (s : Finset ι) : fourierCoeff w (s.map e.toEmbedding) = fourierCoeff v s :=
    rename_coeff e v s
  refine ⟨Fintype.card ι, w, fun x => hv (cubes e x), ?_, ?_⟩
  · calc
      singletonSum w = ∑ i : ι, fourierCoeff w {e i} :=
        (e.sum_comp (fun j => fourierCoeff w {j})).symm
      _ = singletonSum v := by
        unfold singletonSum
        apply Finset.sum_congr rfl
        intro i _
        simpa using co {i}
  · unfold fourierDegree
    apply Finset.sup_le
    intro s hs
    change s.card ≤ fourierDegree v
    let t := s.map e.symm.toEmbedding
    have ht : t.map e.toEmbedding = s := by
      ext j
      constructor
      · intro hj
        obtain ⟨i, hi, he⟩ := Finset.mem_map.mp hj
        obtain ⟨l, hl, hle⟩ := Finset.mem_map.mp hi
        change e i = j at he
        change e.symm l = i at hle
        rw [← he, ← hle, e.apply_symm_apply]
        exact hl
      · intro hj
        exact Finset.mem_map.mpr ⟨e.symm j, Finset.mem_map.mpr ⟨j,hj,rfl⟩,
          e.apply_symm_apply j⟩
    have hn : fourierCoeff v t ≠ 0 := by
      rw [← co t, ht]
      exact (Finset.mem_filter.mp hs).2
    simpa only [t, Finset.card_map] using support_card v t hn

private theorem degree_pos_of_gain (v : Cube ι → ℝ) (h : 0 < singletonSum v) :
    0 < fourierDegree v := by
  classical
  by_contra! hz
  have zero (i : ι) : fourierCoeff v {i} = 0 := by
    by_contra hn
    have hh : 1 ≤ fourierDegree v := by simpa using support_card v {i} hn
    omega
  simp [singletonSum, zero] at h

theorem notP_of_witness {n : ℕ} (f : Cube (Fin n) → ℝ) (hf : IsBoolean f)
    (win : Real.sqrt (fourierDegree f) < singletonSum f) : ¬ P := by
  classical
  have fp := lt_of_le_of_lt (Real.sqrt_nonneg _) win
  have hd : 0 < Real.sqrt (fourierDegree f) :=
    Real.sqrt_pos.2 (by exact_mod_cast degree_pos_of_gain f fp)
  let r := singletonSum f / Real.sqrt (fourierDegree f)
  have hr : 1 < r := (lt_div_iff₀ hd).2 (by simpa using win)
  have hr0 : 0 ≤ r := le_trans zero_le_one hr.le
  have rel : r * Real.sqrt (fourierDegree f) = singletonSum f := div_mul_cancel₀ _ hd.ne'
  have hg : IsBoolean (gate (fourierCoeff f)) := by rwa [gate_inversion]
  have many (k : ℕ) : ∃ m : ℕ, ∃ v : Cube (Fin m) → ℝ, IsBoolean v ∧
      0 < singletonSum v ∧ r^k * Real.sqrt (fourierDegree v) ≤ singletonSum v := by
    induction k with
    | zero => exact ⟨n, f, hf, fp, by simpa using win.le⟩
    | succ k ih =>
      obtain ⟨m,v,hv,vp,lv⟩ := ih
      obtain ⟨w,hw,dw,lw⟩ := amplify_step (fourierCoeff f) (fourierDegree f) v
        hg (support_card f) hv
      change singletonSum f * singletonSum v ≤ singletonSum w at lw
      obtain ⟨p,u,hu,lu,du⟩ := finite_copy w hw
      have up : 0 < singletonSum u := by
        rw [lu]
        exact lt_of_lt_of_le (mul_pos fp vp) lw
      refine ⟨p,u,hu,up,?_⟩
      have ds : Real.sqrt (fourierDegree u) ≤
          Real.sqrt (fourierDegree f) * Real.sqrt (fourierDegree v) := by
        calc
          _ ≤ Real.sqrt ((fourierDegree f : ℝ) * (fourierDegree v : ℝ)) :=
            Real.sqrt_le_sqrt (by exact_mod_cast (du.trans dw))
          _ = _ := Real.sqrt_mul (Nat.cast_nonneg _) _
      calc
        r^(k+1) * Real.sqrt (fourierDegree u) ≤
            r^(k+1) * (Real.sqrt (fourierDegree f) * Real.sqrt (fourierDegree v)) :=
          mul_le_mul_of_nonneg_left ds (pow_nonneg hr0 _)
        _ = singletonSum f * (r^k * Real.sqrt (fourierDegree v)) := by
          rw [← rel, pow_succ]
          ring
        _ ≤ singletonSum f * singletonSum v := mul_le_mul_of_nonneg_left lv fp.le
        _ ≤ singletonSum w := lw
        _ = singletonSum u := lu.symm
  rintro ⟨C,hC⟩
  obtain ⟨k,hk⟩ : ∃ k : ℕ, C < r^k := pow_unbounded_of_one_lt C hr
  obtain ⟨m,v,hv,vp,lv⟩ := many k
  have hp : 0 < Real.sqrt (fourierDegree v) :=
    Real.sqrt_pos.2 (by exact_mod_cast degree_pos_of_gain v vp)
  exact (not_lt_of_ge (lv.trans (hC m v hv))) (mul_lt_mul_of_pos_right hk hp)

theorem P_iff_sharp : P ↔ ∀ n : ℕ, ∀ f : Cube (Fin n) → ℝ, IsBoolean f →
    singletonSum f ≤ Real.sqrt (fourierDegree f) := by
  constructor
  · intro h n f hf
    exact le_of_not_gt (fun win => notP_of_witness f hf win h)
  · intro h
    exact ⟨1, fun n f hf => by simpa using h n f hf⟩

def zsign (b : Bool) : ℤ := if b then -1 else 1

def numerator {n : ℕ} (z : Cube (Fin n) → Bool) (s : Finset (Fin n)) : ℤ :=
  ∑ x : Cube (Fin n), zsign (z x) * ∏ i ∈ s, zsign (x i)

private theorem zsign_cast (b : Bool) : (zsign b : ℝ) = sign b := by
  cases b <;> norm_num [zsign, sign]

private theorem numerator_spec {n : ℕ} (z : Cube (Fin n) → Bool) (s : Finset (Fin n)) :
    (numerator z s : ℝ) = (2 : ℝ)^n * fourierCoeff (fun x => sign (z x)) s := by
  rw [coeff_average, average]
  have hc : (Fintype.card (Cube (Fin n)) : ℝ) = 2^n := by simp [Cube, Fintype.card_pi]
  rw [hc, ← mul_assoc, mul_inv_cancel₀ (by positivity : (2 : ℝ)^n ≠ 0), one_mul]
  simp [numerator, character, zsign_cast]

/-- A truth-table certificate using only integer tests, with no balance constraint. -/
theorem notP_of_table {n d : ℕ} (z : Cube (Fin n) → Bool)
    (cap : ∀ s : Finset (Fin n), d < s.card → numerator z s = 0)
    (positive : 0 < ∑ i : Fin n, numerator z {i})
    (strict : ((2 : ℤ)^n)^2 * (d : ℤ) < (∑ i : Fin n, numerator z {i})^2) :
    ¬ P := by
  let f (x : Cube (Fin n)) := sign (z x)
  let c : ℝ := 2^n
  have hc : 0 < c := by dsimp [c]; positivity
  have eqn (s : Finset (Fin n)) : (numerator z s : ℝ) = c * fourierCoeff f s :=
    numerator_spec z s
  have lin : ((∑ i : Fin n, numerator z {i} : ℤ) : ℝ) = c * singletonSum f := by
    rw [Int.cast_sum, singletonSum, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => eqn {i})
  have dd : fourierDegree f ≤ d := by
    unfold fourierDegree
    apply Finset.sup_le
    intro s hs
    by_contra! h
    have e := eqn s
    rw [cap s h, Int.cast_zero] at e
    exact (Finset.mem_filter.mp hs).2 ((mul_eq_zero.mp e.symm).resolve_left hc.ne')
  have hf : IsBoolean f := by
    intro x
    cases h : z x <;> simp [f, sign, h]
  apply notP_of_witness f hf
  have sd : (fourierDegree f : ℝ) ≤ (d : ℝ) := by exact_mod_cast dd
  refine lt_of_le_of_lt (Real.sqrt_le_sqrt sd) ?_
  have hp : 0 < c * singletonSum f := by
    rw [← lin]
    exact_mod_cast positive
  have bw : c^2 * (d : ℝ) < (c * singletonSum f)^2 := by
    rw [← lin]
    dsimp only [c]
    exact_mod_cast strict
  by_contra! h
  have low : (c * singletonSum f)^2 ≤ (c * Real.sqrt (d : ℝ))^2 := by
    simpa only [pow_two] using
      mul_self_le_mul_self hp.le (mul_le_mul_of_nonneg_left h hc.le)
  rw [mul_pow c (Real.sqrt (d : ℝ)), Real.sq_sqrt (Nat.cast_nonneg d)] at low
  exact (not_lt_of_ge low) bw

end RandomGauge
```
