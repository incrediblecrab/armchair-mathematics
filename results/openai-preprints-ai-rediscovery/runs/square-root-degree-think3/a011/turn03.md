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

private theorem row_char (T : Finset (ι × κ)) (x : Cube (ι × κ)) :
    character T x = ∏ i, character (row T i) (fun j => x (i,j)) := by
  calc
    _ = ∏ p : ι × κ, if p ∈ T then sign (x p) else 1 := by
      rw [← Finset.prod_filter]
      simp [character]
    _ = _ := by simp only [Fintype.prod_prod_type,character,row,Finset.prod_filter]

private theorem row_card (T : Finset (ι × κ)) :
    T.card = ∑ i, (row T i).card := by
  have count {α : Type*} [Fintype α] [DecidableEq α] (s : Finset α) :
      (∑ j, if j ∈ s then (1 : ℕ) else 0) = s.card := by
    rw [← Finset.sum_filter]
    simp
  rw [← count T,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  simpa only [row,Finset.mem_filter,Finset.mem_univ,true_and] using count (row T i)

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
  have hp : (∏ i, ∑ y, g i y) = ∑ z : ι → Cube κ, ∏ i, g i (z i) := by
    first | exact Fintype.prod_sum _ | exact Fintype.prod_sum | exact?
  unfold average
  rw [hc,Nat.cast_pow,hs,← hp,Finset.prod_mul_distrib]
  simp [inv_pow]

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
  · simpa only [part,masked,hi,ite_true] using cf_empty (g i)
  · simp [part,masked,hi,cf_one]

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
  · simp [part,hi,mul_assoc,mul_comm,mul_left_comm]
  · simp [part,hi,cf_one]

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
    · simp only [hi,ite_true,part] at hh ⊢
      exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩)
    · simp only [part,hi,ite_false,cf_one] at hh ⊢
      by_cases he : (∅ : Finset κ) = row T i
      · rw [← he]; simp
      · simp [he] at hh
  have hall := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hrow i)
  have hfilter : Finset.univ.filter (fun i => i ∈ s) = s := by ext; simp
  rw [← Finset.sum_filter,hfilter,← row_card] at hall
  exact (not_le_of_gt hbig) (hall.trans (budget s ha))

/-- The fair controls carry no singleton signal. Only the number of recursive
    inputs in a monomial multiplies the old degree; all controls together
    contribute an additive cost, even if they select different outer gates. -/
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

end
end BiasedRow
```
