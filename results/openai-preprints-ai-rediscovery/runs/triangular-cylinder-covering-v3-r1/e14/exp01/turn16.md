```lean
open scoped ENNReal Classical

private theorem clone_collision {α β : Type*} [DecidableEq β] {n : ℕ}
    (f : Fin n → α → β)
    (hpair : ∀ i j, i ≠ j → Function.Injective (fun x => (f i x, f j x)))
    (s : Finset α) :
    2 * (∑ i, (s.card - (s.image (f i)).card)) + s.card ≤ s.card ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    let bad := Finset.univ.filter fun i => f i x ∈ s.image (f i)
    let S (y : α) := Finset.univ.filter fun i => f i x = f i y
    have hone (y : α) (hy : y ∈ s) : (S y).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro i hi j hj
      by_contra hn
      have he : x = y := hpair i j hn (Prod.ext (Finset.mem_filter.mp hi).2
        (Finset.mem_filter.mp hj).2)
      exact hx (he.symm ▸ hy)
    have hsub : bad ⊆ s.biUnion S := by
      intro i hi
      obtain ⟨y,hy,he⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hi).2
      exact Finset.mem_biUnion.mpr ⟨y,hy,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he.symm⟩⟩
    have hb : bad.card ≤ s.card := calc
      _ ≤ (s.biUnion S).card := Finset.card_le_card hsub
      _ ≤ ∑ y ∈ s, (S y).card := Finset.card_biUnion_le
      _ ≤ ∑ _y ∈ s, 1 := Finset.sum_le_sum hone
      _ = _ := by simp
    have he (i : Fin n) :
        (insert x s).card - ((insert x s).image (f i)).card =
          (s.card - (s.image (f i)).card) + (if i ∈ bad then 1 else 0) := by
      have hle : (s.image (f i)).card ≤ s.card := Finset.card_image_le
      by_cases hi : f i x ∈ s.image (f i)
      · have hb' : i ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
        simp only [if_pos hb', Finset.card_insert_of_notMem hx, Finset.image_insert,
          Finset.insert_eq_of_mem hi]
        omega
      · have hb' : i ∉ bad := fun h => hi (Finset.mem_filter.mp h).2
        simp only [if_neg hb', Finset.card_insert_of_notMem hx, Finset.image_insert,
          Finset.card_insert_of_notMem hi, add_zero]
        omega
    have hsum : (∑ i : Fin n, if i ∈ bad then 1 else 0 : ℕ) = bad.card := by
      rw [← Finset.sum_filter]
      simp
    simp_rw [he]
    rw [Finset.sum_add_distrib, hsum, Finset.card_insert_of_notMem hx]
    nlinarith only [ih,hb]

theorem motif_clone_local {α β : Type*} [DecidableEq β] {n q : ℕ}
    (f : Fin n → α → β)
    (hpair : ∀ i j, i ≠ j → Function.Injective (fun x => (f i x, f j x)))
    (s : Finset α) (hs : s.card ≤ q) (B : Set α) (A : Fin n → Set β)
    (hnear : ∀ i, ∀ x ∈ s, x ∈ B → f i x ∈ A i) :
    (2*n+1-q) * (s.filter fun x => x ∈ B).card ≤
      2 * ∑ i, ((s.image (f i)).filter fun y => y ∈ A i).card := by
  classical
  let T := s.filter fun x => x ∈ B
  have ht : T.card ≤ q := (Finset.card_le_card (Finset.filter_subset _ _)).trans hs
  have hc := clone_collision f hpair T
  have eqn : (∑ i, (T.card - (T.image (f i)).card)) +
      (∑ i, (T.image (f i)).card) = n * T.card := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _i : Fin n, T.card := Finset.sum_congr rfl fun i _ =>
        Nat.sub_add_cancel Finset.card_image_le
      _ = _ := by simp
  have hsub (i : Fin n) : T.image (f i) ⊆ (s.image (f i)).filter fun y => y ∈ A i := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hsx,hBx⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hsx,hnear i x hsx hBx⟩
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => Finset.card_le_card (hsub i)
  change (2*n+1-q)*T.card ≤ _
  by_cases hq : q ≤ 2*n+1
  · have H : ((2*n+1-q)+q)*T.card = (2*n+1)*T.card := by rw [Nat.sub_add_cancel hq]
    have H' := Nat.mul_le_mul_left T.card ht
    nlinarith only [H,H',hc,eqn,hsum]
  · rw [Nat.sub_eq_zero_of_le (by omega : 2*n+1 ≤ q),zero_mul]
    exact Nat.zero_le _

private theorem clone_lintegral_sum {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (s : Finset ι) (f : ι → Ω → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    (∫⁻ w, ∑ i ∈ s, f i w ∂μ) = ∑ i ∈ s, ∫⁻ w, f i w ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [lintegral_add_left (hf i),ih]

theorem motif_clone_counting_measure {Ω α β : Type*} [MeasurableSpace Ω] [DecidableEq β]
    {n q : ℕ} (μ : Measure Ω) (F : Ω → Finset α) (f : Fin n → α → β)
    (hpair : ∀ i j, i ≠ j → Function.Injective (fun x => (f i x, f j x)))
    (B : Set α) (A : Fin n → Set β) (cap : Fin n → ℝ≥0∞)
    (hgeom : ∀ᵐ w ∂μ, (F w).card ≤ q ∧ ∀ i, ∀ x ∈ F w, x ∈ B → f i x ∈ A i)
    (hm : ∀ i, Measurable (fun w => ((((F w).image (f i)).filter
      fun y => y ∈ A i).card : ℝ≥0∞)))
    (hB : Measurable (fun w => (((F w).filter fun x => x ∈ B).card : ℝ≥0∞)))
    (hcap : ∀ i, (∫⁻ w, ((((F w).image (f i)).filter fun y => y ∈ A i).card : ℝ≥0∞) ∂μ)
      ≤ cap i) :
    ((2*n+1-q : ℕ) : ℝ≥0∞) * (∫⁻ w, (((F w).filter fun x => x ∈ B).card : ℝ≥0∞) ∂μ) ≤
      2 * ∑ i, cap i := by
  classical
  let g (i : Fin n) (w : Ω) : ℝ≥0∞ :=
    (((F w).image (f i)).filter fun y => y ∈ A i).card
  let b (w : Ω) : ℝ≥0∞ := ((F w).filter fun x => x ∈ B).card
  let k : ℝ≥0∞ := (2*n+1-q : ℕ)
  change k * (∫⁻ w, b w ∂μ) ≤ _
  calc
    _ = ∫⁻ w, k * b w ∂μ := (lintegral_const_mul k hB).symm
    _ ≤ ∫⁻ w, ∑ i, (2 : ℝ≥0∞) * g i w ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hgeom] with w hw
      rw [← Finset.mul_sum]
      dsimp only [k,b,g]
      exact_mod_cast motif_clone_local f hpair (F w) hw.1 B A hw.2
    _ = ∑ i, (2 : ℝ≥0∞) * ∫⁻ w, g i w ∂μ := by
      rw [clone_lintegral_sum μ Finset.univ (fun i w => (2 : ℝ≥0∞)*g i w)
        (fun i => measurable_const.mul (hm i))]
      exact Finset.sum_congr rfl fun i _ => lintegral_const_mul 2 (hm i)
    _ ≤ ∑ i, (2 : ℝ≥0∞) * cap i :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hcap i) (by positivity)
    _ = _ := (Finset.mul_sum ..).symm

-- Combine the localized estimate across a fractional cover. The left
-- side uses FULL cardinality, so it bounds even a motif priced at its
-- exact optimal line-cover number, not just the seven-point reward four.
theorem motif_clone_fractional_upper {Ω α : Type*} [MeasurableSpace Ω]
    {m : ℕ} (μ : Measure Ω) (F : Ω → Finset α) (B : Fin m → Set α)
    (price cap : Fin m → ℝ≥0∞) (k : ℝ≥0∞)
    (hc : ∀ᵐ w ∂μ, ∀ x ∈ F w, 1 ≤ ∑ j, if x ∈ B j then price j else 0)
    (hm : ∀ j, Measurable (fun w => (((F w).filter fun x => x ∈ B j).card : ℝ≥0∞)))
    (hb : ∀ j, k * (∫⁻ w, (((F w).filter fun x => x ∈ B j).card : ℝ≥0∞) ∂μ) ≤ cap j) :
    k * (∫⁻ w, ((F w).card : ℝ≥0∞) ∂μ) ≤ ∑ j, price j * cap j := by
  classical
  let b (j : Fin m) (w : Ω) : ℝ≥0∞ := ((F w).filter fun x => x ∈ B j).card
  have h (w : Ω) (hw : ∀ x ∈ F w, 1 ≤ ∑ j, if x ∈ B j then price j else 0) :
      ((F w).card : ℝ≥0∞) ≤ ∑ j, price j * b j w := by
    calc
      _ = ∑ _x ∈ F w, (1 : ℝ≥0∞) := by simp
      _ ≤ ∑ x ∈ F w, ∑ j, if x ∈ B j then price j else 0 := Finset.sum_le_sum hw
      _ = ∑ j, ∑ x ∈ F w, if x ∈ B j then price j else 0 := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        rw [← Finset.sum_filter]
        simp [b, mul_comm]
  have hi : (∫⁻ w, ((F w).card : ℝ≥0∞) ∂μ) ≤ ∑ j, price j * (∫⁻ w, b j w ∂μ) := by
    calc
      _ ≤ ∫⁻ w, ∑ j, price j * b j w ∂μ :=
        lintegral_mono_ae (hc.mono fun w hw => h w hw)
      _ = _ := by
        rw [clone_lintegral_sum μ Finset.univ (fun j w => price j * b j w)
          (fun j => measurable_const.mul (hm j))]
        exact Finset.sum_congr rfl fun j _ => lintegral_const_mul _ (hm j)
  calc
    _ ≤ k * ∑ j, price j * (∫⁻ w, b j w ∂μ) :=
      mul_le_mul_of_nonneg_left hi (zero_le _)
    _ = ∑ j, price j * (k * ∫⁻ w, b j w ∂μ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
    _ ≤ _ := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hb j) (zero_le _)
```
