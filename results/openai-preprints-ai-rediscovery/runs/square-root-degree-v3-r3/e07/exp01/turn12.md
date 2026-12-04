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

private theorem avg_inst {α : Type*} (A B : Fintype α) (f : α → ℝ) :
    @average α A f = @average α B f :=
  congrArg (fun I : Fintype α => @average α I f) (Subsingleton.elim A B)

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
    by_cases h : i ∈ s
    · rw [if_pos h]
      apply congrArg (fun q : Cube (κ i) → ℝ => fourierCoeff q (t i))
      funext y
      simp [branch, h]
    · have eq : branch b s i = fun _ => (1 : ℝ) := by funext y; simp [branch, h]
      rw [eq, coeff_one, if_neg h]
  rw [fourierCoeff]
  simp only [he, avg_sum, avg_scale]
  refine Finset.sum_congr rfl fun s _ => congrArg (fourierCoeff g s * ·) ?_
  exact (avg_inst _ _ (w s)).trans ((hm s).trans (Finset.prod_congr rfl fun i _ => hc s i))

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

private theorem attain_degree {α : Type*} [Fintype α] (f : Cube α → ℝ)
    (hp : 0 < fourierDegree f) :
    ∃ t : Finset α, t ≠ ∅ ∧ fourierCoeff f t ≠ 0 ∧ t.card = fourierDegree f := by
  let A := Finset.univ.filter (fun s : Finset α => fourierCoeff f s ≠ 0)
  change 0 < A.sup Finset.card at hp
  have hA : A.Nonempty := by
    by_contra h
    have he := Finset.not_nonempty_iff_eq_empty.mp h
    simp [he] at hp
  obtain ⟨t, ht, hm⟩ := Finset.exists_max_image A Finset.card hA
  have e : t.card = A.sup Finset.card :=
    le_antisymm (Finset.le_sup (f := Finset.card) ht) (Finset.sup_le hm)
  refine ⟨t, ?_, (Finset.mem_filter.mp ht).2, e⟩
  intro he
  rw [← e, he, Finset.card_empty] at hp
  exact (lt_irrefl _ hp)

theorem degree_compose_eq (hp : ∀ i, 0 < fourierDegree (fun y => sign (b i y))) :
    fourierDegree (compose g b) = weightedDegree g (fun i => fourierDegree (fun y => sign (b i y))) := by
  apply le_antisymm (degree_compose_le g b)
  unfold weightedDegree
  refine Finset.sup_le fun s hs => ?_
  let A := Finset.univ.filter (fun z : Finset ι => s ⊆ z ∧ fourierCoeff g z ≠ 0)
  have hsA : s ∈ A := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, Finset.Subset.rfl, (Finset.mem_filter.mp hs).2⟩
  obtain ⟨z, hA, hmax⟩ := Finset.exists_max_image A Finset.card ⟨s, hsA⟩
  obtain ⟨hsz, hz⟩ := (Finset.mem_filter.mp hA).2
  choose v hv using fun i => attain_degree (fun y => sign (b i y)) (hp i)
  let t (i : ι) : Finset (κ i) := if i ∈ z then v i else ∅
  have hn : fourierCoeff (compose g b) (Finset.univ.sigma t) ≠ 0 := by
    rw [coeff_compose, Finset.sum_eq_single z]
    · apply mul_ne_zero hz
      apply Finset.prod_ne_zero_iff.mpr
      intro i _
      by_cases hi : i ∈ z
      · simpa [t, hi] using (hv i).2.1
      · simp [t, hi]
    · intro u _ hne
      by_cases hu : fourierCoeff g u = 0
      · simp [hu]
      · have hnot : ¬ z ⊆ u := by
          intro hzu
          have huA : u ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsz.trans hzu, hu⟩
          exact hne (Finset.eq_of_subset_of_card_le hzu (hmax _ huA)).symm
        obtain ⟨i, hiz, hiu⟩ := Finset.not_subset.mp hnot
        apply mul_eq_zero_of_right
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        simp [t, hiu, hiz, (hv i).1]
    · simp
  calc
    (∑ i ∈ s, fourierDegree (fun y => sign (b i y))) ≤
        ∑ i ∈ z, fourierDegree (fun y => sign (b i y)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsz (fun _ _ _ => Nat.zero_le _)
    _ = (Finset.univ.sigma t).card := by
      rw [Finset.card_sigma]
      have hcard (i : ι) : (t i).card =
          if i ∈ z then fourierDegree (fun y => sign (b i y)) else 0 := by
        by_cases hi : i ∈ z <;> simp [t, hi, (hv i).2.2]
      simp [hcard, Finset.sum_ite_mem]
    _ ≤ fourierDegree (compose g b) :=
      Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)

def response (m : ι → ℝ) : ℝ := ∑ s : Finset ι, fourierCoeff g s * ∏ i ∈ s, m i

def slope (m : ι → ℝ) (i : ι) : ℝ :=
  ∑ s : Finset ι, fourierCoeff g s *
    ((if i ∈ s then (1 : ℝ) else 0) * ∏ k ∈ Finset.univ.erase i, if k ∈ s then m k else 1)

def mass {α : Type*} [Fintype α] (f : Cube α → ℝ) : ℝ :=
  ∑ i, |fourierCoeff f {i}|

private theorem coeff_empty {α : Type*} [Fintype α] (f : Cube α → ℝ) :
    fourierCoeff f ∅ = average f := by
  simp [fourierCoeff, character]

set_option maxHeartbeats 2000000 in
theorem mean_compose :
    average (compose g b) = response g (fun i => average (fun y => sign (b i y))) := by
  let t (i : ι) : Finset (κ i) := ∅
  let m (i : ι) := average (fun y => sign (b i y))
  have ht : Finset.univ.sigma t = ∅ := by ext ⟨i,j⟩; simp [t]
  have he := coeff_compose g b t
  have hleft : average (compose g b) = fourierCoeff (compose g b) (Finset.univ.sigma t) :=
    (coeff_empty (compose g b)).symm.trans (congrArg (fourierCoeff (compose g b)) ht.symm)
  refine hleft.trans (he.trans ?_)
  unfold response
  refine Finset.sum_congr rfl fun s _ => congrArg (fourierCoeff g s * ·) ?_
  calc
    _ = ∏ i, if i ∈ s then m i else 1 := by
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hi : i ∈ s
      · simp only [hi, if_true]
        exact coeff_empty (fun y => sign (b i y))
      · simp [hi, t]
    _ = ∏ i ∈ s, m i := by rw [Finset.prod_ite_mem, Finset.univ_inter]

theorem singleton_compose (i : ι) (j : κ i) :
    fourierCoeff (compose g b) {⟨i,j⟩} =
      slope g (fun k => average (fun y => sign (b k y))) i *
        fourierCoeff (fun y => sign (b i y)) {j} := by
  let t := fibers ({⟨i,j⟩} : Finset (Sigma κ))
  have hi : t i = {j} := by ext l; simp [t, fibers]
  have ht (k : ι) (hk : k ≠ i) : t k = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro l hl
    have e : Sigma.mk k l ∈ ({⟨i,j⟩} : Finset (Sigma κ)) := (Finset.mem_filter.mp hl).2
    exact hk (congrArg Sigma.fst (Finset.mem_singleton.mp e))
  let c (s : Finset ι) (k : ι) : ℝ :=
    if k ∈ s then fourierCoeff (fun y => sign (b k y)) (t k)
    else if t k = ∅ then 1 else 0
  have hr (s : Finset ι) :
      (∏ k ∈ Finset.univ.erase i, c s k) =
        ∏ k ∈ Finset.univ.erase i, if k ∈ s then average (fun y => sign (b k y)) else 1 := by
    refine Finset.prod_congr rfl fun k hk => ?_
    simp [c, ht k (Finset.mem_erase.mp hk).1, coeff_empty]
  rw [← sigma_fibers ({⟨i,j⟩} : Finset (Sigma κ)), coeff_compose, slope, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  change fourierCoeff g s * (∏ k, c s k) = _
  rw [← Finset.mul_prod_erase _ (c s) (Finset.mem_univ i), hr s]
  by_cases h : i ∈ s <;> simp [c, hi, h] <;> ring

theorem mass_compose :
    mass (compose g b) = ∑ i, |slope g (fun k => average (fun y => sign (b k y))) i| *
      mass (fun y => sign (b i y)) := by
  unfold mass
  change (∑ z ∈ (Finset.univ : Finset ι).sigma (fun k => (Finset.univ : Finset (κ k))),
    |fourierCoeff (compose g b) {z}|) = _
  rw [Finset.sum_sigma]
  simp only [singleton_compose, abs_mul, Finset.mul_sum]

end
end
end MixedTree
```
