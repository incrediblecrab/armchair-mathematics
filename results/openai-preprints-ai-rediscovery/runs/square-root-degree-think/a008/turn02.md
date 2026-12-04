```lean
namespace TopPartition

private def xorSet {ι : Type*} [DecidableEq ι] (s t : Finset ι) : Finset ι :=
  (s \ t) ∪ (t \ s)

private theorem char_univ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset ι) (x : Cube ι) :
    (∏ i : ι, if i ∈ s then sign (x i) else 1) = character s x := by
  have h : Finset.univ.filter (fun i => i ∈ s) = s := by ext; simp
  rw [← Finset.prod_filter, h]
  rfl

private theorem char_xor {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s t : Finset ι) (x : Cube ι) :
    character (xorSet s t) x = character s x * character t x := by
  simp only [← char_univ, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;>
    simp [xorSet, hs, ht, pack_sign_sq]

private theorem kernel_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x y : Cube ι) :
    (∑ s : Finset ι, character s x * character s y) =
      if x = y then (Fintype.card (Cube ι) : ℝ) else 0 := by
  classical
  have hu : (Finset.univ : Finset ι).powerset = Finset.univ := by ext; simp
  calc
    _ = ∑ s ∈ (Finset.univ : Finset ι).powerset,
        ∏ i ∈ s, (sign (x i) * sign (y i)) := by
          simp only [hu, character, Finset.prod_mul_distrib]
    _ = ∏ i : ι, (1 + sign (x i) * sign (y i)) := (Finset.prod_one_add _).symm
    _ = _ := by
      by_cases he : x = y
      · subst y
        norm_num [Cube, pack_sign_sq]
      · rw [if_neg he]
        obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
          by_contra! h
          exact he (funext h)
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        cases hx : x i <;> cases hy : y i <;> simp_all [sign]

private theorem expand_at {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Cube ι → ℝ) (x : Cube ι) :
    (∑ s : Finset ι, fourierCoeff f s * character s x) = f x := by
  classical
  let c := (Fintype.card (Cube ι) : ℝ)⁻¹
  have hc : (Fintype.card (Cube ι) : ℝ) ≠ 0 := by positivity
  have hf (s : Finset ι) :
      fourierCoeff f s = c * ∑ y, f y * character s y :=
    coeffAvg (inferInstance : Fintype (Cube ι)) f s
  calc
    _ = c * ∑ s : Finset ι, ∑ y : Cube ι,
        f y * (character s y * character s x) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro s _
          simp only [hf, mul_assoc, Finset.sum_mul]
    _ = c * ∑ y : Cube ι, f y * ∑ s : Finset ι,
        character s y * character s x := by
          congr 1
          rw [Finset.sum_comm]
          simp only [Finset.mul_sum]
    _ = f x := by
      simp_rw [kernel_sum]
      rw [Finset.sum_eq_single x]
      · dsimp only [c]
        field_simp [hc] <;> simp [mul_comm]
      · intro y _ hy
        rw [if_neg hy, mul_zero]
      · simp

private theorem convolution {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Cube ι → ℝ) (hf : IsBoolean f) (u : Finset ι) :
    (∑ t : Finset ι, fourierCoeff f t * fourierCoeff f (xorSet t u)) =
      if (∅ : Finset ι) = u then 1 else 0 := by
  classical
  have shift (t : Finset ι) :
      fourierCoeff (fun x => f x * character t x) u = fourierCoeff f (xorSet t u) := by
    simp only [coeffAvg (inferInstance : Fintype (Cube ι)), char_xor, mul_assoc]
  have hfun : (fun x => ∑ t : Finset ι,
      fourierCoeff f t * (f x * character t x)) = character (∅ : Finset ι) := by
    funext x
    calc
      _ = f x * ∑ t : Finset ι, fourierCoeff f t * character t x := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by
        rw [expand_at]
        rcases hf x with h | h <;> simp [h, character]
  have H := congrArg (fun g : Cube ι → ℝ => fourierCoeff g u) hfun
  change fourierCoeff (fun x => ∑ t : Finset ι,
    fourierCoeff f t * (f x * character t x)) u = fourierCoeff (character ∅) u at H
  rw [pack_coeff_sum, pack_coeff_ch] at H
  simpa only [pack_coeff_scale, shift] using H

theorem complementary_sum_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Cube ι → ℝ) (hf : IsBoolean f) {d : ℕ}
    (hd : fourierDegree f ≤ d) (hp : 0 < d) (u : Finset ι) (hu : u.card = 2*d) :
    (∑ t ∈ u.powersetCard d, fourierCoeff f t * fourierCoeff f (u \ t)) = 0 := by
  classical
  have cap (s : Finset ι) (hs : fourierCoeff f s ≠ 0) : s.card ≤ d := by
    apply le_trans _ hd
    exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩)
  have restrictTerm (t : Finset ι)
      (ht : fourierCoeff f t * fourierCoeff f (xorSet t u) ≠ 0) :
      t ∈ u.powersetCard d := by
    have h₁ := cap t (left_ne_zero_of_mul ht)
    have h₂ := cap _ (right_ne_zero_of_mul ht)
    have hsub : u ⊆ t ∪ xorSet t u := by
      intro i hi
      by_cases h : i ∈ t <;> simp [xorSet, hi, h]
    have h₃ := Finset.card_le_card hsub
    have h₄ := Finset.card_union_le t (xorSet t u)
    have he : u = t ∪ xorSet t u := Finset.eq_of_subset_of_card_le hsub (by omega)
    apply Finset.mem_powersetCard.mpr
    constructor
    · calc
        t ⊆ t ∪ xorSet t u := fun i hi => Finset.mem_union_left _ hi
        _ = u := he.symm
    · omega
  have simplifyTerm (t : Finset ι) (ht : t ∈ u.powersetCard d) :
      xorSet t u = u \ t := by
    have sub := (Finset.mem_powersetCard.mp ht).1
    ext i
    by_cases h : i ∈ t
    · simp [xorSet, h, sub h]
    · simp [xorSet, h]
  have hne : (∅ : Finset ι) ≠ u := by
    rintro rfl
    simp only [Finset.card_empty] at hu
    omega
  calc
    _ = ∑ t ∈ u.powersetCard d,
        fourierCoeff f t * fourierCoeff f (xorSet t u) :=
      Finset.sum_congr rfl fun t ht => by rw [simplifyTerm t ht]
    _ = ∑ t : Finset ι, fourierCoeff f t * fourierCoeff f (xorSet t u) := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro t _ ht
      by_contra h
      exact ht (restrictTerm t h)
    _ = 0 := by rw [convolution f hf, if_neg hne]

theorem opposite_split {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Cube ι → ℝ) (hf : IsBoolean f) {d : ℕ}
    (hd : fourierDegree f ≤ d) (hp : 0 < d) (u : Finset ι) (hu : u.card = 2*d)
    (s : Finset ι) (hs : s ∈ u.powersetCard d)
    (hn : fourierCoeff f s * fourierCoeff f (u \ s) ≠ 0) :
    ∃ t ∈ u.powersetCard d,
      (fourierCoeff f s * fourierCoeff f (u \ s)) *
      (fourierCoeff f t * fourierCoeff f (u \ t)) < 0 := by
  classical
  by_contra! h
  let p (t : Finset ι) := fourierCoeff f t * fourierCoeff f (u \ t)
  have hx : 0 < ∑ t ∈ u.powersetCard d, p s * p t :=
    Finset.sum_pos' h ⟨s, hs, mul_self_pos.mpr hn⟩
  have hz : (∑ t ∈ u.powersetCard d, p t) = 0 := complementary_sum_zero f hf hd hp u hu
  rw [← Finset.mul_sum, hz, mul_zero] at hx
  exact lt_irrefl _ hx

theorem singleton_bound_of_full_same_sign_top {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Cube ι → ℝ) (hf : IsBoolean f) {d : ℕ} (hd : fourierDegree f ≤ d)
    (hp : 0 < d)
    (htop : ∀ s t : Finset ι, s.card = d → t.card = d →
      0 < fourierCoeff f s * fourierCoeff f t) :
    singletonSum f ≤ Real.sqrt (2 * (d : ℝ)) := by
  classical
  have hsmall : Fintype.card ι < 2*d := by
    by_contra! h
    have hu₀ : 2*d ≤ (Finset.univ : Finset ι).card := by simpa using h
    obtain ⟨u, _, hu⟩ := Finset.exists_subset_card_eq hu₀
    obtain ⟨s, hsu, hsc⟩ := Finset.exists_subset_card_eq (show d ≤ u.card by omega)
    have hs : s ∈ u.powersetCard d := Finset.mem_powersetCard.mpr ⟨hsu,hsc⟩
    have pos (t : Finset ι) (ht : t ∈ u.powersetCard d) :
        0 < fourierCoeff f t * fourierCoeff f (u \ t) := by
      obtain ⟨h₁,h₂⟩ := Finset.mem_powersetCard.mp ht
      apply htop _ _ h₂
      rw [Finset.card_sdiff_of_subset h₁, hu, h₂]
      omega
    obtain ⟨t, ht, hneg⟩ := opposite_split f hf hd hp u hu s hs (pos s hs).ne'
    exact (not_lt_of_ge (mul_pos (pos s hs) (pos t ht)).le) hneg
  let a (i : ι) := fourierCoeff f {i}
  have hB : (∑ i, (a i)^2) ≤ 1 := by
    have H := cut_bessel f hf (Finset.univ.image fun i : ι => ({i} : Finset ι))
    rw [Finset.sum_image] at H
    · exact H
    · intro i _ j _ he
      simpa using he
  let r := Real.sqrt (2 * (d : ℝ))
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hp
  have hr : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hr₂ : r^2 = 2*(d : ℝ) := Real.sq_sqrt (by positivity)
  have hn : (Fintype.card ι : ℝ) < 2*(d : ℝ) := by exact_mod_cast hsmall
  have point (i : ι) : (r*a i-1)^2 = r^2*(a i)^2 - (2*r)*a i + 1 := by ring
  have hv : 0 ≤ ∑ i : ι, (r*a i-1)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  simp_rw [point] at hv
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hv
  change (∑ i, a i) ≤ r
  by_contra! h
  have hl := mul_lt_mul_of_pos_left h hr
  have hb := mul_le_mul_of_nonneg_left hB (sq_nonneg r)
  nlinarith only [hv, hl, hb, hr₂, hn]

noncomputable def maskCost {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℝ) (s : Finset ι) : ℝ :=
  ∑ i : ι, if i ∈ s then w i else 0

private theorem xor_cost {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℝ) (t u : Finset ι) :
    maskCost w t + maskCost w (xorSet t u) =
      maskCost w u + 2 * maskCost w (t \ u) := by
  simp only [maskCost, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases ht : i ∈ t <;> by_cases hu : i ∈ u <;> simp [xorSet, ht, hu] <;> ring

/-- Two disjoint supported masks maximizing the same positive weight must
admit a different maximizing split of their union, with opposite product.
The masks in the new split need not have the same cardinality. -/
theorem weighted_opposite_split {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Cube ι → ℝ) (hf : IsBoolean f) (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (D : ℝ) (cap : ∀ v, fourierCoeff f v ≠ 0 → maskCost w v ≤ D)
    (u s : Finset ι) (hu : u ≠ ∅) (hcost : maskCost w u = 2*D) (hs : s ⊆ u)
    (hn : fourierCoeff f s * fourierCoeff f (u \ s) ≠ 0) :
    ∃ t ⊆ u, maskCost w t = D ∧ maskCost w (u \ t) = D ∧
      (fourierCoeff f s * fourierCoeff f (u \ s)) *
        (fourierCoeff f t * fourierCoeff f (u \ t)) < 0 := by
  classical
  have diff_eq (v : Finset ι) (h : v ⊆ u) : xorSet v u = u \ v := by
    ext i
    by_cases hi : i ∈ v
    · simp [xorSet, hi, h hi]
    · simp [xorSet, hi]
  let p (v : Finset ι) := fourierCoeff f v * fourierCoeff f (xorSet v u)
  have hs' : p s = fourierCoeff f s * fourierCoeff f (u \ s) := by
    simp only [p, diff_eq s hs]
  have hz : (∑ v, p v) = 0 := (convolution f hf u).trans (if_neg hu.symm)
  obtain ⟨t, ht⟩ : ∃ t, p s * p t < 0 := by
    by_contra! h
    have hpos : 0 < ∑ t : Finset ι, p s * p t :=
      Finset.sum_pos' (fun t _ => h t)
        ⟨s, Finset.mem_univ _, mul_self_pos.mpr (hs'.symm ▸ hn)⟩
    rw [← Finset.mul_sum, hz, mul_zero] at hpos
    exact lt_irrefl _ hpos
  have hnt : p t ≠ 0 := right_ne_zero_of_mul ht.ne
  have h₁ := cap t (left_ne_zero_of_mul hnt)
  have h₂ := cap (xorSet t u) (right_ne_zero_of_mul hnt)
  have he := xor_cost w t u
  rw [hcost] at he
  have hsub : t ⊆ u := by
    intro i hi
    by_contra h
    have hi' : i ∈ t \ u := Finset.mem_sdiff.mpr ⟨hi,h⟩
    have hp : 0 < maskCost w (t \ u) := by
      apply Finset.sum_pos'
      · intro j _
        split_ifs <;> first | exact (hw j).le | exact le_rfl
      · exact ⟨i, Finset.mem_univ _, by simpa only [if_pos hi'] using hw i⟩
    linarith
  have hzero : maskCost w (t \ u) = 0 := by
    have hempty : t \ u = ∅ := by
      ext i
      simp only [Finset.mem_sdiff, Finset.notMem_empty, iff_false]
      exact fun h => h.2 (hsub h.1)
    simp [hempty, maskCost]
  rw [hzero, mul_zero, add_zero, diff_eq t hsub] at he
  rw [diff_eq t hsub] at h₂
  refine ⟨t, hsub, by linarith, by linarith, ?_⟩
  simpa only [hs', p, diff_eq s hs, diff_eq t hsub] using ht

end TopPartition
```
