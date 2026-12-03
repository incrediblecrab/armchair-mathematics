import Mathlib

open scoped BigOperators

namespace Problem

abbrev Cube (ι : Type*) := ι → Bool

def sign (b : Bool) : ℝ := if b then -1 else 1

noncomputable def average {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  (Fintype.card α : ℝ)⁻¹ * ∑ x, f x

noncomputable def character {ι : Type*} (s : Finset ι) (x : Cube ι) : ℝ :=
  ∏ i ∈ s, sign (x i)

noncomputable def fourierCoeff {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) (s : Finset ι) : ℝ := by
  classical
  exact average (fun x => f x * character s x)

noncomputable def fourierDegree {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun s : Finset ι => fourierCoeff f s ≠ 0)).sup Finset.card

def IsBoolean {α : Type*} (f : α → ℝ) : Prop :=
  ∀ x, f x = -1 ∨ f x = 1

noncomputable def singletonSum {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) : ℝ :=
  ∑ i, fourierCoeff f {i}

def P : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, ∀ f : Cube (Fin n) → ℝ, IsBoolean f →
    singletonSum f ≤ C * Real.sqrt (fourierDegree f)


noncomputable section
attribute [local instance 10] Classical.propDecidable
set_option maxHeartbeats 1200000

theorem jf_sign_mul_self (b : Bool) : sign b * sign b = 1 := by
  cases b <;> norm_num [sign]

theorem jf_sign_not (b : Bool) : sign (!b) = -sign b := by
  cases b <;> norm_num [sign]

theorem jf_kernel {ι : Type*} [Fintype ι] (x y : Cube ι) :
    (∑ s : Finset ι, character s x * character s y) =
      if x = y then (Fintype.card (Cube ι) : ℝ) else 0 := by
  classical
  calc
    _ = ∑ s ∈ (Finset.univ : Finset ι).powerset,
        ∏ i ∈ s, (sign (x i) * sign (y i)) := by
          simp [character, Finset.prod_mul_distrib]
    _ = ∏ i : ι, (1 + sign (x i) * sign (y i)) := by
          simp [add_comm (1 : ℝ), Finset.prod_add]
    _ = _ := by
      split_ifs with h
      · subst y
        simp [jf_sign_mul_self, Cube, Fintype.card_pi] <;> norm_num
      · obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
          by_contra! hh
          exact h (funext hh)
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        cases hx : x i <;> cases hy : y i <;> simp_all [sign]

theorem jf_inversion {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) (x : Cube ι) :
    (∑ s : Finset ι, fourierCoeff f s * character s x) = f x := by
  classical
  calc
    _ = (Fintype.card (Cube ι) : ℝ)⁻¹ *
        ∑ s : Finset ι, ∑ y : Cube ι, f y * (character s y * character s x) := by
          simp only [fourierCoeff, average, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    _ = _ := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, jf_kernel]
      simp [mul_ite] <;> field_simp

theorem jf_parseval_pair {ι : Type*} [Fintype ι] (f g : Cube ι → ℝ) :
    (∑ s : Finset ι, fourierCoeff f s * fourierCoeff g s) =
      average (fun x => f x * g x) := by
  classical
  calc
    _ = (Fintype.card (Cube ι) : ℝ)⁻¹ *
        ∑ s : Finset ι, ∑ x : Cube ι, f x * (fourierCoeff g s * character s x) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro s _
          change ((_⁻¹ * ∑ x, f x * character s x) * fourierCoeff g s) = _
          rw [mul_assoc, Finset.sum_mul]
          congr 1
          apply Finset.sum_congr rfl
          intro x _
          ring
    _ = _ := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, jf_inversion] <;> rfl

def jf_flip {ι : Type*} (i : ι) : Cube ι ≃ Cube ι where
  toFun x j := if j = i then !(x j) else x j
  invFun x j := if j = i then !(x j) else x j
  left_inv x := by funext j; by_cases h : j = i <;> simp [h]
  right_inv x := by funext j; by_cases h : j = i <;> simp [h]

theorem jf_flip_twice {ι : Type*} (i : ι) (x : Cube ι) :
    jf_flip i (jf_flip i x) = x := (jf_flip i).left_inv x

theorem jf_char_flip {ι : Type*} (i : ι) (s : Finset ι) (x : Cube ι) :
    character s (jf_flip i x) = if i ∈ s then -character s x else character s x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [character]
  | @insert j s hj ih =>
    have hins (y : Cube ι) : character (insert j s) y = sign (y j) * character s y := by
      simp [character, hj]
    rw [hins, hins, ih]
    by_cases h : j = i
    · subst j; simp [hj, jf_flip, jf_sign_not]
    · by_cases hi : i ∈ s <;> simp [h, Ne.symm h, hi, jf_flip]

theorem jf_coeff_flip {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) (i : ι) (s : Finset ι) :
    fourierCoeff (fun x => f (jf_flip i x)) s =
      if i ∈ s then -fourierCoeff f s else fourierCoeff f s := by
  classical
  change _⁻¹ * (∑ x, f (jf_flip i x) * character s x) = _
  rw [← (jf_flip i).sum_comp (fun x => f (jf_flip i x) * character s x)]
  simp_rw [jf_flip_twice, jf_char_flip]
  by_cases hi : i ∈ s <;> simp [hi, fourierCoeff, average, Finset.sum_neg_distrib]

def jf_D {ι : Type*} (f : Cube ι → ℝ) (i : ι) (x : Cube ι) : ℝ :=
  (f x - f (jf_flip i x)) / 2

theorem jf_coeff_sub {ι : Type*} [Fintype ι] (f g : Cube ι → ℝ) (s : Finset ι) :
    fourierCoeff (fun x => f x - g x) s = fourierCoeff f s - fourierCoeff g s := by
  classical
  simp only [fourierCoeff, average, sub_mul, Finset.sum_sub_distrib, mul_sub]

theorem jf_coeff_D {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) (i : ι) (s : Finset ι) :
    fourierCoeff (jf_D f i) s = if i ∈ s then fourierCoeff f s else 0 := by
  classical
  calc
    _ = fourierCoeff (fun x => f x - f (jf_flip i x)) s / 2 := by
      simp only [fourierCoeff, average, jf_D, div_mul_eq_mul_div, ← Finset.sum_div]
      ring
    _ = _ := by rw [jf_coeff_sub, jf_coeff_flip]; split <;> ring

theorem jf_singleton_influence {ι : Type*} [Fintype ι] (f : Cube ι → ℝ)
    (hf : IsBoolean f) (i : ι) :
    |fourierCoeff f {i}| ≤ ∑ s : Finset ι, if i ∈ s then (fourierCoeff f s)^2 else 0 := by
  classical
  have hsingle : fourierCoeff (jf_D f i) {i} = fourierCoeff f {i} := by
    simp [jf_coeff_D]
  calc
    _ = |fourierCoeff (jf_D f i) {i}| := by rw [hsingle]
    _ ≤ average (fun x => jf_D f i x * jf_D f i x) := by
      unfold fourierCoeff average
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (Fintype.card (Cube ι) : ℝ)⁻¹)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro x _
      rcases hf x with h | h <;> rcases hf (jf_flip i x) with h' | h' <;>
        cases b : x i <;> norm_num [jf_D, h, h', character, b, sign]
    _ = _ := by
      rw [← jf_parseval_pair]
      apply Finset.sum_congr rfl
      intro s _
      rw [jf_coeff_D]
      split_ifs <;> ring

def jf_IsJunta {ι : Type*} (J : Finset ι) (g : Cube ι → ℝ) : Prop :=
  ∀ x y, (∀ j ∈ J, x j = y j) → g x = g y

theorem jf_junta_coeff_zero {ι : Type*} [Fintype ι] {g : Cube ι → ℝ}
    {J s : Finset ι} (hg : jf_IsJunta J g) {i : ι} (hi : i ∉ J) (hs : i ∈ s) :
    fourierCoeff g s = 0 := by
  classical
  have he : (fun x => g (jf_flip i x)) = g := by
    funext x
    apply hg
    intro j hj
    have hji : j ≠ i := fun h => hi (h ▸ hj)
    simp [jf_flip, hji]
  have h := jf_coeff_flip g i s
  rw [he, if_pos hs] at h
  linarith

theorem jf_average_mul {α : Type*} [Fintype α] (c : ℝ) (f : α → ℝ) :
    average (fun x => c * f x) = c * average f := by
  unfold average
  rw [← Finset.mul_sum]
  ring

theorem jf_junta_tail {ι : Type*} [Fintype ι] (f g : Cube ι → ℝ)
    (J : Finset ι) (hf : IsBoolean f) (hg : IsBoolean g) (hj : jf_IsJunta J g) :
    ∑ i ∈ Finset.univ \ J, |fourierCoeff f {i}| ≤
      4 * (fourierDegree f : ℝ) * average (fun x => if f x = g x then 0 else 1) := by
  classical
  have hsq : (∑ s : Finset ι, (fourierCoeff (fun x => f x - g x) s)^2) =
      4 * average (fun x => if f x = g x then 0 else 1) := by
    simp only [pow_two, jf_parseval_pair]
    rw [← jf_average_mul]
    congr 1
    funext x
    rcases hf x with h | h <;> rcases hg x with k | k <;> norm_num [h, k]
  calc
    _ ≤ ∑ i ∈ Finset.univ \ J, ∑ s : Finset ι,
        if i ∈ s then (fourierCoeff f s)^2 else 0 :=
      Finset.sum_le_sum (fun i _ => jf_singleton_influence f hf i)
    _ = ∑ s : Finset ι, ∑ i ∈ Finset.univ \ J,
        if i ∈ s then (fourierCoeff f s)^2 else 0 := Finset.sum_comm
    _ ≤ ∑ s : Finset ι, (fourierDegree f : ℝ) * (fourierCoeff (fun x => f x - g x) s)^2 := by
      apply Finset.sum_le_sum
      intro s _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      by_cases he : ((Finset.univ \ J).filter (fun i => i ∈ s)).Nonempty
      · obtain ⟨i, hi⟩ := he
        obtain ⟨hout, hs⟩ := Finset.mem_filter.mp hi
        rw [jf_coeff_sub, jf_junta_coeff_zero hj (Finset.mem_sdiff.mp hout).2 hs, sub_zero]
        by_cases hc : fourierCoeff f s = 0
        · simp [hc]
        · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          have hsub : ((Finset.univ \ J).filter (fun j => j ∈ s)) ⊆ s :=
            fun _ h => (Finset.mem_filter.mp h).2
          have hd : s.card ≤ fourierDegree f := by
            unfold fourierDegree
            exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
          exact_mod_cast (Finset.card_le_card hsub).trans hd
      · rw [Finset.not_nonempty_iff_eq_empty.mp he]
        simp only [Finset.card_empty, Nat.cast_zero, zero_mul]
        positivity
    _ = _ := by rw [← Finset.mul_sum, hsq]; ring

theorem jf_avg_map {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (f : β → ℝ) :
    average (fun x => f (e x)) = average f := by
  unfold average
  rw [Fintype.card_congr e, e.sum_comp]

theorem jf_avg_prod {α β : Type*} [Fintype α] [Fintype β] (f : α × β → ℝ) :
    average f = average (fun a => average (fun b => f (a,b))) := by
  simp only [average, Fintype.card_prod, Nat.cast_mul, mul_inv_rev, Fintype.sum_prod_type,
    ← Finset.mul_sum]
  ring

theorem jf_avg_swap {α β : Type*} [Fintype α] [Fintype β] (f : α → β → ℝ) :
    average (fun a => average (f a)) = average (fun b => average (fun a => f a b)) := by
  simp only [average, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  ring

theorem jf_avg_mulR {α : Type*} [Fintype α] (f : α → ℝ) (r : ℝ) :
    average (fun a => f a * r) = average f * r := by
  simp only [average, ← Finset.sum_mul, mul_assoc]

theorem jf_avg_bool (f : Bool → ℝ) : average f = (f false + f true) / 2 := by
  simp [average] <;> ring

def jf_aug {α : Type*} (x : Cube α) (t : Bool) : Cube (Option α)
  | none => t
  | some i => x i

def jf_augE (α : Type*) : (Cube α × Bool) ≃ Cube (Option α) where
  toFun p := jf_aug p.1 p.2
  invFun y := (fun a => y (some a), y none)
  left_inv p := rfl
  right_inv y := by funext a; cases a <;> rfl

theorem jf_avg_aug {α : Type*} [Fintype α] (f : Cube (Option α) → ℝ) :
    average f = average (fun x : Cube α => average (fun t : Bool => f (jf_aug x t))) := by
  calc
    _ = average (fun p : Cube α × Bool => f (jf_aug p.1 p.2)) :=
      (jf_avg_map (jf_augE α) f).symm
    _ = _ := jf_avg_prod _

theorem jf_avg_glue {α β : Type*} [Fintype α] [Fintype β] (f : Cube (α ⊕ β) → ℝ) :
    average f = average (fun x : Cube α => average (fun z : Cube β => f (Sum.elim x z))) := by
  calc
    _ = average (fun p : Cube α × Cube β => f (Sum.elim p.1 p.2)) :=
      (jf_avg_map (Equiv.sumArrowEquivProdArrow α β Bool).symm f).symm
    _ = _ := jf_avg_prod _

def jf_twist {β : Type*} (t : Bool) : Cube β ≃ Cube β where
  toFun η b := if t then !(η b) else η b
  invFun η b := if t then !(η b) else η b
  left_inv η := by funext b; cases t <;> simp
  right_inv η := by funext b; cases t <;> simp

def jf_input {α β : Type*} (η : Cube β) (y : Cube (Option α)) : Cube (α ⊕ β) :=
  Sum.elim (fun a => y (some a)) (jf_twist (y none) η)

def jf_fold {α β : Type*} (f : Cube (α ⊕ β) → ℝ) (η : Cube β) (y : Cube (Option α)) : ℝ :=
  f (jf_input η y)

def jf_OddCube {α : Type*} (f : Cube α → ℝ) : Prop :=
  ∀ x, f (fun i => !(x i)) = -f x

theorem jf_fold_boolean {α β : Type*} {f : Cube (α ⊕ β) → ℝ} (hf : IsBoolean f)
    (η : Cube β) : IsBoolean (jf_fold f η) := fun y => hf (jf_input η y)

theorem jf_fold_odd {α β : Type*} {f : Cube (α ⊕ β) → ℝ} (hf : jf_OddCube f)
    (η : Cube β) : jf_OddCube (jf_fold f η) := by
  intro y
  change f _ = -f (jf_input η y)
  rw [← hf]
  apply congrArg f
  funext i
  cases i with
  | inl a => rfl
  | inr b => cases h : y none <;> simp [jf_input, jf_twist, h]

theorem jf_fold_mean {α β : Type*} [Fintype β] (f : Cube (α ⊕ β) → ℝ)
    (y : Cube (Option α)) :
    average (fun η => jf_fold f η y) =
      average (fun η : Cube β => f (Sum.elim (fun a => y (some a)) η)) :=
  jf_avg_map (jf_twist (y none)) (fun η => f (Sum.elim (fun a => y (some a)) η))

theorem jf_fold_weight {α β : Type*} [Fintype α] [Fintype β] (f : Cube (α ⊕ β) → ℝ)
    (w : Cube (Option α) → ℝ) :
    average (fun η : Cube β => average (fun y => jf_fold f η y * w y)) =
      average (fun z : Cube α => average (fun η : Cube β => f (Sum.elim z η)) *
        ((w (jf_aug z false) + w (jf_aug z true)) / 2)) := by
  rw [jf_avg_swap, jf_avg_aug]
  congr 1
  funext z
  rw [jf_avg_bool]
  simp only [jf_avg_mulR, jf_fold_mean, jf_aug]
  ring

theorem jf_coeff_as_avg {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) (s : Finset ι)
    (I : Fintype (Cube ι)) :
    fourierCoeff f s = @average (Cube ι) I (fun x => f x * character s x) := by
  unfold fourierCoeff
  exact congrArg (fun k : Fintype (Cube ι) =>
    @average (Cube ι) k (fun x => f x * character s x)) (Subsingleton.elim _ _)

theorem jf_fold_coeff_mean {α β : Type*} [Fintype α] [Fintype β] (f : Cube (α ⊕ β) → ℝ)
    (i : Option α) :
    average (fun η : Cube β => fourierCoeff (jf_fold f η) {i}) =
      match i with
      | none => 0
      | some a => fourierCoeff f {Sum.inl a} := by
  calc
    _ = average (fun η : Cube β => average (fun y : Cube (Option α) =>
        jf_fold f η y * character {i} y)) := by
      apply congrArg (fun u : Cube β → ℝ => average u)
      funext η
      exact jf_coeff_as_avg (jf_fold f η) {i} _
    _ = _ := by
      rw [jf_fold_weight f (fun y => character {i} y)]
      cases i with
      | none => simp [character, jf_aug, sign, average]
      | some a =>
        change _ = fourierCoeff f {Sum.inl a}
        rw [jf_coeff_as_avg f {Sum.inl a} (inferInstance : Fintype (Cube (α ⊕ β)))]
        rw [jf_avg_glue (fun u => f u * character {Sum.inl a} u)]
        have h (r : ℝ) : (r + r) / 2 = r := by ring
        simp [character, jf_aug, h, jf_avg_mulR]

theorem jf_avg_fin_sum {α β : Type*} [Fintype α] [Fintype β] (u : α → β → ℝ) :
    average (fun a => ∑ b, u a b) = ∑ b, average (fun a => u a b) := by
  unfold average
  rw [Finset.sum_comm, Finset.mul_sum]

theorem jf_fold_sum_mean {α β : Type*} [Fintype α] [Fintype β] (f : Cube (α ⊕ β) → ℝ) :
    average (fun η : Cube β => singletonSum (jf_fold f η)) =
      ∑ a : α, fourierCoeff f {Sum.inl a} := by
  unfold singletonSum
  rw [jf_avg_fin_sum]
  simp_rw [jf_fold_coeff_mean]
  simp [Fintype.sum_option]

theorem jf_exists_ge_avg {α : Type*} [Fintype α] [Nonempty α] (u : α → ℝ) :
    ∃ a, average u ≤ u a := by
  have hc : (Fintype.card α : ℝ) ≠ 0 := by positivity
  have he : (∑ _a : α, average u) = ∑ a, u a := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, average]
    rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  obtain ⟨a, _, ha⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty he.le
  exact ⟨a, ha⟩

theorem jf_fold_exists {α β : Type*} [Fintype α] [Fintype β] (f : Cube (α ⊕ β) → ℝ) :
    ∃ η : Cube β, (∑ a : α, fourierCoeff f {Sum.inl a}) ≤ singletonSum (jf_fold f η) := by
  simpa only [jf_fold_sum_mean] using jf_exists_ge_avg (fun η : Cube β => singletonSum (jf_fold f η))

def jf_src {α β : Type*} : α ⊕ β → Option α
  | .inl a => some a
  | .inr _ => none

theorem jf_input_dep {α β : Type*} (η : Cube β) (y z : Cube (Option α)) (i : α ⊕ β)
    (h : y (jf_src i) = z (jf_src i)) : jf_input η y i = jf_input η z i := by
  cases i with
  | inl a => exact h
  | inr b =>
    change y none = z none at h
    change (if y none then !(η b) else η b) = (if z none then !(η b) else η b)
    rw [h]

theorem jf_char_input_junta {α β : Type*} (η : Cube β) (s : Finset (α ⊕ β)) :
    jf_IsJunta (s.image jf_src) (fun y => character s (jf_input η y)) := by
  intro y z h
  unfold character
  apply Finset.prod_congr rfl
  intro i hi
  exact congrArg sign (jf_input_dep η y z i (h _ (Finset.mem_image_of_mem _ hi)))

theorem jf_pull_zero {α β : Type*} [Fintype α] (η : Cube β) (s : Finset (α ⊕ β))
    (r : Finset (Option α)) (hlt : s.card < r.card) :
    fourierCoeff (fun y => character s (jf_input η y)) r = 0 := by
  by_cases he : ∃ i ∈ r, i ∉ s.image jf_src
  · obtain ⟨i, hr, hi⟩ := he
    exact jf_junta_coeff_zero (jf_char_input_junta η s) hi hr
  · have hsub : r ⊆ s.image jf_src := by
      intro i hi
      by_contra hu
      exact he ⟨i, hi, hu⟩
    exact ((not_le_of_gt hlt) ((Finset.card_le_card hsub).trans Finset.card_image_le)).elim

theorem jf_coeff_sum {ι κ : Type*} [Fintype ι] [Fintype κ] (u : κ → Cube ι → ℝ)
    (r : Finset ι) :
    fourierCoeff (fun y => ∑ k, u k y) r = ∑ k, fourierCoeff (u k) r := by
  simp only [fourierCoeff, average, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]

theorem jf_coeff_cmul {ι : Type*} [Fintype ι] (c : ℝ) (u : Cube ι → ℝ) (r : Finset ι) :
    fourierCoeff (fun y => c * u y) r = c * fourierCoeff u r := by
  simp only [fourierCoeff, average, mul_assoc, ← Finset.mul_sum]
  ring

theorem jf_card_le_degree {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) (s : Finset ι)
    (hs : fourierCoeff f s ≠ 0) : s.card ≤ fourierDegree f := by
  unfold fourierDegree
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩)

theorem jf_fold_degree {α β : Type*} [Fintype α] [Fintype β] (f : Cube (α ⊕ β) → ℝ)
    (η : Cube β) : fourierDegree (jf_fold f η) ≤ fourierDegree f := by
  apply Finset.sup_le
  intro r hr
  have hne : fourierCoeff (jf_fold f η) r ≠ 0 := (Finset.mem_filter.mp hr).2
  by_contra! hlt
  apply hne
  have hexp : jf_fold f η = fun y =>
      ∑ s : Finset (α ⊕ β), fourierCoeff f s * character s (jf_input η y) := by
    funext y
    exact (jf_inversion f _).symm
  rw [hexp, jf_coeff_sum (fun s y => fourierCoeff f s * character s (jf_input η y)) r]
  apply Finset.sum_eq_zero
  intro s _
  rw [jf_coeff_cmul (fourierCoeff f s) (fun y => character s (jf_input η y)) r]
  by_cases hs : fourierCoeff f s = 0
  · rw [hs, zero_mul]
  · rw [jf_pull_zero η s r (lt_of_le_of_lt (jf_card_le_degree f s hs) hlt), mul_zero]

theorem jf_fold_witness {α β : Type*} [Fintype α] [Fintype β] (f g : Cube (α ⊕ β) → ℝ)
    (hf : IsBoolean f) (ho : jf_OddCube f) (hg : IsBoolean g)
    (hj : jf_IsJunta ((Finset.univ : Finset α).image (Sum.inl : α → α ⊕ β)) g)
    (hgap : 4 * (fourierDegree f : ℝ) * average (fun x => if f x = g x then 0 else 1) <
      singletonSum f - Real.sqrt (fourierDegree f)) :
    ∃ η : Cube β, IsBoolean (jf_fold f η) ∧ jf_OddCube (jf_fold f η) ∧
      fourierDegree (jf_fold f η) ≤ fourierDegree f ∧
      Real.sqrt (fourierDegree (jf_fold f η)) < singletonSum (jf_fold f η) := by
  let J := (Finset.univ : Finset α).image (Sum.inl : α → α ⊕ β)
  have ht := jf_junta_tail f g J hf hg hj
  have hJ : (∑ i ∈ J, fourierCoeff f {i}) = ∑ a : α, fourierCoeff f {Sum.inl a} := by
    apply Finset.sum_image
    exact fun _ _ _ _ h => Sum.inl.inj h
  have hid := Finset.sum_sdiff (f := fun i : α ⊕ β => fourierCoeff f {i}) (Finset.subset_univ J)
  rw [hJ] at hid
  have hlo : (∑ i ∈ Finset.univ \ J, fourierCoeff f {i}) ≤
      ∑ i ∈ Finset.univ \ J, |fourierCoeff f {i}| :=
    Finset.sum_le_sum (fun i _ => le_abs_self _)
  obtain ⟨η, he⟩ := jf_fold_exists f
  have hd := jf_fold_degree f η
  refine ⟨η, jf_fold_boolean hf η, jf_fold_odd ho η, hd, ?_⟩
  apply lt_of_le_of_lt (Real.sqrt_le_sqrt (Nat.cast_le.mpr hd))
  unfold singletonSum at hgap
  linarith only [hgap, ht, hid, hlo, he]

end



end Problem
