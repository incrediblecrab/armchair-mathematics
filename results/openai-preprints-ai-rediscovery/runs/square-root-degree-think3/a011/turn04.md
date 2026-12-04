```lean
namespace BiasedRow

noncomputable section

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

private def masked (s : Finset ι) (p : ι → ℝ) (i : ι) : ℝ :=
  if i ∈ s then p i else 1

def value (a : Finset ι → ℝ) (p : ι → ℝ) : ℝ :=
  ∑ s, a s * ∏ i, masked s p i

def slope (a : Finset ι → ℝ) (p : ι → ℝ) (k : ι) : ℝ :=
  ∑ s, if k ∈ s then a s * ∏ i ∈ Finset.univ.erase k, masked s p i else 0

def build (a : Finset ι → ℝ) (g : ι → Cube κ → ℝ) (x : Cube (ι × κ)) : ℝ :=
  value a (fun i => g i (fun j => x (i,j)))

private def row (T : Finset (ι × κ)) (i : ι) : Finset κ :=
  Finset.univ.filter (fun j => (i,j) ∈ T)

private def part (s : Finset ι) (g : ι → Cube κ → ℝ) (i : ι) (y : Cube κ) : ℝ :=
  if i ∈ s then g i y else 1

private theorem part_in (s : Finset ι) (g : ι → Cube κ → ℝ) (i : ι) (hi : i ∈ s) :
    part s g i = g i := by
  funext y
  exact if_pos hi

private theorem part_out (s : Finset ι) (g : ι → Cube κ → ℝ) (i : ι) (hi : i ∉ s) :
    part s g i = fun _ => (1 : ℝ) := by
  funext y
  exact if_neg hi

private theorem row_char (T : Finset (ι × κ)) (x : Cube (ι × κ)) :
    character T x = ∏ i, character (row T i) (fun j => x (i,j)) := by
  calc
    _ = ∏ p : ι × κ, if p ∈ T then sign (x p) else 1 := by
      rw [← Finset.prod_filter]
      simp [character]
    _ = _ := by simp only [Fintype.prod_prod_type,character,row,Finset.prod_filter]

private theorem countIndicator {α : Type*} [Fintype α] [DecidableEq α] (s : Finset α) :
    (∑ j, if j ∈ s then (1 : ℕ) else 0) = s.card := by
  rw [← Finset.sum_filter]
  simp

private theorem row_card (T : Finset (ι × κ)) :
    T.card = ∑ i, (row T i).card := by
  rw [← countIndicator T,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  simpa only [row,Finset.mem_filter,Finset.mem_univ,true_and] using countIndicator (row T i)

private theorem independent (g : ι → Cube κ → ℝ) :
    average (fun x : Cube (ι × κ) => ∏ i, g i (fun j => x (i,j))) =
      ∏ i, average (g i) := by
  let e : Cube (ι × κ) ≃ (ι → Cube κ) :=
    { toFun := fun x i j => x (i,j)
      invFun := fun z p => z p.1 p.2
      left_inv := by intro x; funext p; cases p; rfl
      right_inv := by intro z; rfl }
  have hc : Fintype.card (Cube (ι × κ)) =
      (Fintype.card (Cube κ))^(Fintype.card ι) :=
    (Fintype.card_congr e).trans (by simp only [Fintype.card_fun])
  have hs : (∑ x : Cube (ι × κ), ∏ i, g i (fun j => x (i,j))) =
      ∑ z : ι → Cube κ, ∏ i, g i (z i) :=
    e.sum_comp (fun z => ∏ i, g i (z i))
  have hp : (∏ i, ∑ y, g i y) = ∑ z : ι → Cube κ, ∏ i, g i (z i) :=
    Fintype.prod_sum _
  unfold average
  rw [hc,Nat.cast_pow,hs,← hp,Finset.prod_mul_distrib]
  simp

private theorem coeff (a : Finset ι → ℝ) (g : ι → Cube κ → ℝ) (T : Finset (ι × κ)) :
    fourierCoeff (build a g) T =
      ∑ s, a s * ∏ i, fourierCoeff (part s g i) (row T i) := by
  unfold build value
  rw [pack_coeff_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [pack_coeff_scale]
  congr 1
  rw [coeffAvg (inferInstance : Fintype (Cube (ι × κ)))]
  calc
    _ = average (fun x : Cube (ι × κ) =>
        ∏ i, (part s g i (fun j => x (i,j)) *
          character (row T i) (fun j => x (i,j)))) := by
      apply congrArg average
      funext x
      rw [Finset.prod_mul_distrib,← row_char]
      rfl
    _ = _ := by
      simp only [coeffAvg (inferInstance : Fintype (Cube κ))]
      exact independent (fun i y => part s g i y * character (row T i) y)

private theorem cf_empty (f : Cube κ → ℝ) : fourierCoeff f ∅ = average f := by
  rw [coeffAvg (inferInstance : Fintype (Cube κ))]
  simp [character]

private theorem cf_one (T : Finset κ) :
    fourierCoeff (fun _ : Cube κ => (1 : ℝ)) T = if ∅ = T then 1 else 0 := by
  have h : (fun _ : Cube κ => (1 : ℝ)) = character (∅ : Finset κ) := by
    funext y
    simp [character]
  rw [h,pack_coeff_ch]

private theorem part_mean (s : Finset ι) (g : ι → Cube κ → ℝ) (i : ι) :
    fourierCoeff (part s g i) ∅ = masked s (fun j => average (g j)) i := by
  by_cases hi : i ∈ s
  · simp only [part_in s g i hi,cf_empty,masked,hi,ite_true]
  · simp [part_out s g i hi,masked,hi,cf_one]

theorem build_mean (a : Finset ι → ℝ) (g : ι → Cube κ → ℝ) :
    average (build a g) = value a (fun i => average (g i)) := by
  have he (i : ι) : row (∅ : Finset (ι × κ)) i = ∅ := by ext; simp [row]
  rw [← cf_empty (build a g),coeff]
  simp only [he,part_mean,value]

theorem build_single (a : Finset ι → ℝ) (g : ι → Cube κ → ℝ) (k : ι) (j : κ) :
    fourierCoeff (build a g) {(k,j)} =
      slope a (fun i => average (g i)) k * fourierCoeff (g k) {j} := by
  have hk : row ({(k,j)} : Finset (ι × κ)) k = {j} := by ext; simp [row]
  have hne (i : ι) (hi : i ≠ k) : row ({(k,j)} : Finset (ι × κ)) i = ∅ := by
    ext; simp [row,hi]
  rw [coeff,slope,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s _
  let F (i : ι) := fourierCoeff (part s g i) (row {(k,j)} i)
  have he : (∏ i ∈ Finset.univ.erase k, F i) =
      ∏ i ∈ Finset.univ.erase k, masked s (fun u => average (g u)) i := by
    apply Finset.prod_congr rfl
    intro i hi
    dsimp only [F]
    rw [hne i (Finset.mem_erase.mp hi).1,part_mean]
  have hsplit : (∏ i, F i) = F k * ∏ i ∈ Finset.univ.erase k, F i :=
    (Finset.mul_prod_erase _ _ (Finset.mem_univ k)).symm
  change a s * (∏ i, F i) = _
  rw [hsplit,he]
  dsimp only [F]
  rw [hk]
  by_cases hi : k ∈ s
  · simp [part_in s g k hi,hi,mul_assoc,mul_comm,mul_left_comm]
  · simp [part_out s g k hi,hi,cf_one]

theorem build_singletonSum (a : Finset ι → ℝ) (g : ι → Cube κ → ℝ) :
    singletonSum (build a g) =
      ∑ i, slope a (fun j => average (g j)) i * singletonSum (g i) := by
  unfold singletonSum
  rw [Fintype.sum_prod_type]
  simp only [build_single,Finset.mul_sum]

theorem build_degree (a : Finset ι → ℝ) (g : ι → Cube κ → ℝ) (D : ℕ)
    (budget : ∀ s, a s ≠ 0 → ∑ i ∈ s, fourierDegree (g i) ≤ D) :
    fourierDegree (build a g) ≤ D := by
  classical
  apply Finset.sup_le
  intro T hT
  have hn := (Finset.mem_filter.mp hT).2
  rw [coeff] at hn
  by_contra! hbig
  apply hn
  apply Finset.sum_eq_zero
  intro s _
  by_cases ha : a s = 0
  · simp [ha]
  suffices hz : (∏ i, fourierCoeff (part s g i) (row T i)) = 0 by rw [hz,mul_zero]
  by_contra hp
  have hpart (i : ι) : fourierCoeff (part s g i) (row T i) ≠ 0 :=
    fun h => hp (Finset.prod_eq_zero (Finset.mem_univ i) h)
  have hrow (i : ι) : (row T i).card ≤ if i ∈ s then fourierDegree (g i) else 0 := by
    have hh := hpart i
    by_cases hi : i ∈ s
    · rw [part_in s g i hi] at hh
      rw [if_pos hi]
      exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩)
    · rw [part_out s g i hi,cf_one] at hh
      rw [if_neg hi]
      by_cases he : (∅ : Finset κ) = row T i
      · simp [← he]
      · exact (hh (if_neg he)).elim
  have hall := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hrow i)
  have hfilter : Finset.univ.filter (fun i => i ∈ s) = s := by ext; simp
  rw [← Finset.sum_filter,hfilter,← row_card] at hall
  exact (not_le_of_gt hbig) (hall.trans (budget s ha))

theorem controlled_step (E : Finset ι) (a : Finset ι → ℝ) (d : ℕ)
    (boolean : ∀ p : ι → ℝ, IsBoolean p → value a p = -1 ∨ value a p = 1)
    (cap : ∀ s, a s ≠ 0 → (s.filter (fun i => i ∈ E)).card ≤ d)
    (g b : Cube κ → ℝ) (hg : IsBoolean g) (hb : IsBoolean b)
    (eb : average b = 0) (lb : singletonSum b = 0) :
    let p : ι → ℝ := fun i => if i ∈ E then average g else 0
    ∃ G : Cube (ι × κ) → ℝ, IsBoolean G ∧ average G = value a p ∧
      singletonSum G = (∑ i ∈ E, slope a p i) * singletonSum g ∧
      fourierDegree G ≤ d * fourierDegree g + Fintype.card ι * fourierDegree b := by
  let p : ι → ℝ := fun i => if i ∈ E then average g else 0
  let leaf (i : ι) : Cube κ → ℝ := if i ∈ E then g else b
  have em (i : ι) : average (leaf i) = p i := by by_cases h : i ∈ E <;> simp [p,leaf,h,eb]
  have lm (i : ι) : slope a p i * singletonSum (leaf i) =
      if i ∈ E then slope a p i * singletonSum g else 0 := by
    by_cases h : i ∈ E <;> simp [leaf,h,lb]
  refine ⟨build a leaf,?_,?_,?_,?_⟩
  · intro x
    apply boolean
    intro i
    by_cases hi : i ∈ E
    · simpa only [leaf,hi,ite_true] using hg (fun j => x (i,j))
    · simpa only [leaf,hi,ite_false] using hb (fun j => x (i,j))
  · rw [build_mean]
    exact congrArg (value a) (funext em)
  · rw [build_singletonSum,show (fun i => average (leaf i)) = p from funext em]
    simp_rw [lm]
    rw [← Finset.sum_filter,Finset.sum_mul]
    have hfilter : Finset.univ.filter (fun i => i ∈ E) = E := by ext; simp
    rw [hfilter]
  · apply build_degree
    intro s hs
    have hp (i : ι) : fourierDegree (leaf i) ≤
        (if i ∈ E then fourierDegree g else 0) + fourierDegree b := by
      by_cases h : i ∈ E <;> simp [leaf,h]
    have hh := Finset.sum_le_sum (s := s) (fun i _ => hp i)
    rw [Finset.sum_add_distrib,← Finset.sum_filter] at hh
    simp only [Finset.sum_const,nsmul_eq_mul] at hh
    exact hh.trans (add_le_add (Nat.mul_le_mul_right _ (cap s hs))
      (Nat.mul_le_mul_right _ (Finset.card_le_univ s)))

private theorem topCoeff (g : Cube κ → ℝ) (hg : 0 < fourierDegree g) :
    ∃ t, fourierCoeff g t ≠ 0 ∧ t.card = fourierDegree g := by
  classical
  by_contra hn
  have hh : fourierDegree g ≤ fourierDegree g - 1 := by
    apply Finset.sup_le
    intro t ht
    have hc : t.card ≤ fourierDegree g := Finset.le_sup (f := Finset.card) ht
    have he : t.card ≠ fourierDegree g := fun h => hn ⟨t,(Finset.mem_filter.mp ht).2,h⟩
    omega
  omega

private theorem maximal_cost (a : Finset ι → ℝ) (g : ι → Cube κ → ℝ)
    (pos : ∀ i, 0 < fourierDegree (g i)) (s : Finset ι) (hs : a s ≠ 0)
    (hmax : ∀ t, s ⊆ t → t ≠ s → a t = 0) :
    ∑ i ∈ s, fourierDegree (g i) ≤ fourierDegree (build a g) := by
  classical
  let R (i : ι) := Classical.choose (topCoeff (g i) (pos i))
  have hR (i : ι) : fourierCoeff (g i) (R i) ≠ 0 ∧ (R i).card = fourierDegree (g i) :=
    Classical.choose_spec (topCoeff (g i) (pos i))
  let T := Finset.univ.filter (fun p : ι × κ => p.1 ∈ s ∧ p.2 ∈ R p.1)
  have hit {i : ι} (hi : i ∈ s) : row T i = R i := by ext j; simp [row,T,hi]
  have skip {i : ι} (hi : i ∉ s) : row T i = ∅ := by ext j; simp [row,T,hi]
  have off (t : Finset ι) (ht : t ≠ s) :
      a t * (∏ i, fourierCoeff (part t g i) (row T i)) = 0 := by
    by_cases hst : s ⊆ t
    · rw [hmax t hst ht,zero_mul]
    · have hex : ∃ i ∈ s, i ∉ t := by
        by_contra! h
        exact hst (fun i hi => h i hi)
      obtain ⟨i,hi,hi'⟩ := hex
      have he : (∅ : Finset κ) ≠ R i := by
        intro h
        have hc := (hR i).2
        rw [← h,Finset.card_empty] at hc
        exact (ne_of_gt (pos i)) hc.symm
      have hz : fourierCoeff (part t g i) (row T i) = 0 := by
        rw [hit hi,part_out t g i hi',cf_one,if_neg he]
      have hp : (∏ j, fourierCoeff (part t g j) (row T j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) hz
      rw [hp,mul_zero]
  have diag (i : ι) : fourierCoeff (part s g i) (row T i) ≠ 0 := by
    by_cases hi : i ∈ s
    · rw [hit hi,part_in s g i hi]
      exact (hR i).1
    · simp [skip hi,part_out s g i hi,cf_one]
  have hn : fourierCoeff (build a g) T ≠ 0 := by
    rw [coeff,Finset.sum_eq_single s]
    · exact mul_ne_zero hs (Finset.prod_ne_zero_iff.mpr (fun i _ => diag i))
    · exact fun t _ ht => off t ht
    · simp
  have hc (i : ι) : (row T i).card = if i ∈ s then fourierDegree (g i) else 0 := by
    by_cases hi : i ∈ s
    · rw [hit hi,if_pos hi]
      exact (hR i).2
    · simp [skip hi,hi]
  have hfilter : Finset.univ.filter (fun i => i ∈ s) = s := by ext; simp
  have size : T.card = ∑ i ∈ s, fourierDegree (g i) := by
    rw [row_card]
    simp_rw [hc]
    rw [← Finset.sum_filter,hfilter]
  rw [← size]
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)

theorem support_cost_le_degree (a : Finset ι → ℝ) (g : ι → Cube κ → ℝ)
    (pos : ∀ i, 0 < fourierDegree (g i)) (s : Finset ι) (hs : a s ≠ 0) :
    ∑ i ∈ s, fourierDegree (g i) ≤ fourierDegree (build a g) := by
  classical
  let U := Finset.univ.filter (fun t : Finset ι => s ⊆ t ∧ a t ≠ 0)
  have hsU : s ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _,Subset.rfl,hs⟩
  obtain ⟨t,ht,htmax⟩ := U.exists_max_image Finset.card ⟨s,hsU⟩
  have ht' : s ⊆ t ∧ a t ≠ 0 := (Finset.mem_filter.mp ht).2
  have hm (u : Finset ι) (htu : t ⊆ u) (hut : u ≠ t) : a u = 0 := by
    by_contra hu
    have huU : u ∈ U := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,ht'.1.trans htu,hu⟩
    exact hut (Finset.eq_of_subset_of_card_le htu (htmax u huU)).symm
  calc
    _ ≤ ∑ i ∈ t, fourierDegree (g i) :=
      Finset.sum_le_sum_of_subset_of_nonneg ht'.1 (fun _ _ _ => Nat.zero_le _)
    _ ≤ _ := maximal_cost a g pos t ht'.2 hm

theorem build_degree_eq (a : Finset ι → ℝ) (g : ι → Cube κ → ℝ)
    (pos : ∀ i, 0 < fourierDegree (g i)) :
    fourierDegree (build a g) =
      (Finset.univ.filter (fun s => a s ≠ 0)).sup (fun s => ∑ i ∈ s, fourierDegree (g i)) := by
  classical
  apply le_antisymm
  · apply build_degree
    intro s hs
    exact Finset.le_sup (f := fun t : Finset ι => ∑ i ∈ t, fourierDegree (g i))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs⟩)
  · apply Finset.sup_le
    intro s hs
    exact support_cost_le_degree a g pos s (Finset.mem_filter.mp hs).2

/-- A weighted slope certificate at the inner means transfers the sharp
    bound to the composite, with its actual Fourier degree. -/
theorem sqrt_transfer (a : Finset ι → ℝ) (g : ι → Cube κ → ℝ)
    (pos : ∀ i, 0 < fourierDegree (g i))
    (leaf : ∀ i, |singletonSum (g i)| ≤ Real.sqrt (fourierDegree (g i)))
    (cert : ∀ w : ι → ℝ, (∀ i, 0 ≤ w i) → ∃ s : Finset ι, a s ≠ 0 ∧
      ∑ i, |slope a (fun j => average (g j)) i| * w i ≤ Real.sqrt (∑ i ∈ s, (w i)^2)) :
    |singletonSum (build a g)| ≤ Real.sqrt (fourierDegree (build a g)) := by
  let w (i : ι) : ℝ := Real.sqrt (fourierDegree (g i))
  obtain ⟨s,hs,h⟩ := cert w (fun i => Real.sqrt_nonneg _)
  have hs2 : (∑ i ∈ s, (w i)^2) = ((∑ i ∈ s, fourierDegree (g i) : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact Real.sq_sqrt (Nat.cast_nonneg _)
  have hcost : ((∑ i ∈ s, fourierDegree (g i) : ℕ) : ℝ) ≤
      (fourierDegree (build a g) : ℝ) := by
    exact_mod_cast support_cost_le_degree a g pos s hs
  rw [build_singletonSum]
  calc
    _ ≤ ∑ i, |slope a (fun j => average (g j)) i * singletonSum (g i)| := by
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |slope a (fun j => average (g j)) i| * w i := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (leaf i) (abs_nonneg _)
    _ ≤ Real.sqrt (∑ i ∈ s, (w i)^2) := h
    _ ≤ _ := by rw [hs2]; exact Real.sqrt_le_sqrt hcost

end
end BiasedRow
```
