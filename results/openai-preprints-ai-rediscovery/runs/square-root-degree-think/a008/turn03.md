```lean
namespace QuotaFace

/-- If a face differs from a constant at exactly one corner, its free
coordinates are contained together in a supported Fourier mask. -/
theorem corner_support {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Cube ι → ℝ) (B : Finset ι) (hB : B.Nonempty) (y : Cube ι) (b : ℝ)
    (hy : f y ≠ b)
    (hface : ∀ x : Cube ι, (∀ i, i ∉ B → x i = y i) → x ≠ y → f x = b) :
    ∃ s : Finset ι, B ⊆ s ∧ fourierCoeff f s ≠ 0 := by
  classical
  let K (x : Cube ι) := character B x *
    ∏ i ∈ Bᶜ, (1 + sign (x i) * sign (y i))
  have expand (x : Cube ι) :
      K x = ∑ t ∈ Bᶜ.powerset, character t y * character (B ∪ t) x := by
    dsimp only [K]
    rw [Finset.prod_one_add, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t ht
    have hd : Disjoint B t := Finset.disjoint_left.mpr fun i hi hit =>
      (Finset.mem_compl.mp ((Finset.mem_powerset.mp ht) hit)) hi
    simp only [character, Finset.prod_union hd, Finset.prod_mul_distrib]
    ring
  have hKy : K y ≠ 0 := by
    have hc : character B y ≠ 0 := by
      intro he
      have hh := cut_char_self B y
      rw [he, zero_mul] at hh
      norm_num at hh
    dsimp only [K]
    apply mul_ne_zero hc
    simp only [pack_sign_sq]
    positivity
  have off (x : Cube ι) (h : ¬ ∀ i, i ∉ B → x i = y i) : K x = 0 := by
    push_neg at h
    obtain ⟨i, hi, hxy⟩ := h
    have hz : 1 + sign (x i) * sign (y i) = 0 := by
      cases ha : x i <;> cases hb : y i <;> simp_all [sign]
    dsimp only [K]
    rw [Finset.prod_eq_zero (Finset.mem_compl.mpr hi) hz, mul_zero]
  let g (x : Cube ι) := f x - b
  have hn : average (fun x => g x * K x) ≠ 0 := by
    unfold average
    apply mul_ne_zero (by positivity)
    rw [Finset.sum_eq_single y]
    · exact mul_ne_zero (sub_ne_zero.mpr hy) hKy
    · intro x _ hxy
      by_cases h : ∀ i, i ∉ B → x i = y i
      · simp [g, hface x h hxy]
      · rw [off x h, mul_zero]
    · simp
  have av : average (fun x => g x * K x) =
      ∑ t ∈ Bᶜ.powerset, character t y * fourierCoeff g (B ∪ t) := by
    calc
      _ = average (fun x => ∑ t ∈ Bᶜ.powerset,
          character t y * (g x * character (B ∪ t) x)) := by
        apply congrArg average
        funext x
        rw [expand, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by
        rw [cut_avg_sum Bᶜ.powerset (fun t x => character t y * (g x * character (B ∪ t) x))]
        exact Finset.sum_congr rfl fun t _ => by
          rw [cut_avg_scale, coeffAvg (inferInstance : Fintype (Cube ι))]
  by_contra! h
  apply hn
  rw [av]
  apply Finset.sum_eq_zero
  intro t _
  have sub : B ⊆ B ∪ t := fun i hi => Finset.mem_union_left _ hi
  have hne : (∅ : Finset ι) ≠ B ∪ t := by
    obtain ⟨i, hi⟩ := hB
    intro he
    have hm := sub hi
    rw [← he] at hm
    exact Finset.notMem_empty i hm
  have hc : fourierCoeff (fun _ : Cube ι => b) (B ∪ t) = 0 := by
    have hh := pack_coeff_scale b (character (∅ : Finset ι)) (B ∪ t)
    rw [pack_coeff_ch, if_neg hne, mul_zero] at hh
    simpa [character] using hh
  have hg : fourierCoeff g (B ∪ t) =
      fourierCoeff f (B ∪ t) - fourierCoeff (fun _ : Cube ι => b) (B ∪ t) := by
    simp only [g, coeffAvg (inferInstance : Fintype (Cube ι)), average, sub_mul,
      Finset.sum_sub_distrib, mul_sub]
  rw [hg, h _ sub, hc, sub_zero, mul_zero]

noncomputable def score {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (o x : Cube ι) : ℝ :=
  ∑ i, if x i = o i then w i else 0

private theorem score_gain {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (o low high : Cube ι) (j : ι)
    (hl : low j ≠ o j) (hh : high j = o j)
    (hinc : ∀ i, low i = o i → high i = o i) :
    score w o low + w j ≤ score w o high := by
  classical
  have h (i : ι) :
      (if low i = o i then w i else 0) + (if i = j then w j else 0) ≤
        (if high i = o i then w i else 0) := by
    by_cases he : i = j
    · subst i; simp [hl, hh]
    · by_cases hm : low i = o i
      · simp [he, hm, hinc i hm]
      · by_cases hn : high i = o i <;> simp [he, hm, hn, hw]
  simpa [score, Finset.sum_add_distrib] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)

private theorem third_bit (a b c : Bool) (hab : a ≠ b) (hbc : b ≠ c) : a = c := by
  cases a <;> cases b <;> cases c <;> simp_all

/-- At a swing in coordinate `j`, all coordinates at least as heavy as
`j` are covered by two supported masks, both containing `j`. -/
theorem swing_cover {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Cube ι → ℝ) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (o : Cube ι) (θ : ℝ)
    (hf : ∀ x, f x = if θ ≤ score w o x then -1 else 1)
    (A : Finset ι) (j : ι) (hj : j ∈ A) (hmin : ∀ i ∈ A, w j ≤ w i)
    (low high : Cube ι) (hl : low j ≠ o j) (hh : high j = o j)
    (hrest : ∀ i, i ≠ j → high i = low i) (hswing : f low ≠ f high) :
    ∃ s t : Finset ι, fourierCoeff f s ≠ 0 ∧ fourierCoeff f t ≠ 0 ∧
      j ∈ s ∩ t ∧ A ⊆ s ∪ t := by
  classical
  have gap : score w o high = score w o low + w j := by
    calc
      _ = ∑ i, ((if low i = o i then w i else 0) + if i = j then w j else 0) := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases he : i = j
        · subst i; simp [hh, hl]
        · simp [he, hrest i he]
      _ = _ := by simp [score, Finset.sum_add_distrib]
  have ord : score w o low ≤ score w o high := by linarith [hw j]
  have hlow : score w o low < θ := by
    by_contra! h
    exact hswing (by simp [hf, h, h.trans ord])
  have hhigh : θ ≤ score w o high := by
    by_contra! h
    exact hswing (by simp [hf, not_le.mpr hlow, not_le.mpr h])
  let B := A.filter fun i => high i = o i
  let C := A.filter fun i => low i ≠ o i
  have hjB : j ∈ B := Finset.mem_filter.mpr ⟨hj, hh⟩
  have hjC : j ∈ C := Finset.mem_filter.mpr ⟨hj, hl⟩
  have witness {x y : Cube ι} (h : x ≠ y) : ∃ i, x i ≠ y i := by
    by_contra! he
    exact h (funext he)
  obtain ⟨s, hs, hfs⟩ := corner_support f B ⟨j,hjB⟩ high 1
    (by rw [hf, if_pos hhigh]; norm_num) (by
      intro x hout hx
      obtain ⟨i, hi⟩ := witness hx
      have hm : i ∈ B := by by_contra hn; exact hi (hout i hn)
      obtain ⟨hiA, hiH⟩ := Finset.mem_filter.mp hm
      have hgain := score_gain w hw o x high i (fun he => hi (he.trans hiH.symm)) hiH
        (fun k hk => by
          by_cases h : k ∈ B
          · exact (Finset.mem_filter.mp h).2
          · rw [← hout k h]; exact hk)
      rw [hf, if_neg (show ¬ θ ≤ score w o x by linarith [hmin i hiA])])
  obtain ⟨t, ht, hft⟩ := corner_support f C ⟨j,hjC⟩ low (-1)
    (by rw [hf, if_neg (not_le.mpr hlow)]; norm_num) (by
      intro x hout hx
      obtain ⟨i, hi⟩ := witness hx
      have hm : i ∈ C := by by_contra hn; exact hi (hout i hn)
      obtain ⟨hiA, hiL⟩ := Finset.mem_filter.mp hm
      have hgain := score_gain w hw o low x i hiL (third_bit _ _ _ hi hiL)
        (fun k hk => by
          by_cases h : k ∈ C
          · exact ((Finset.mem_filter.mp h).2 hk).elim
          · rw [hout k h, hk])
      rw [hf, if_pos (show θ ≤ score w o x by linarith [hmin i hiA])])
  refine ⟨s,t,hfs,hft,Finset.mem_inter.mpr ⟨hs hjB,ht hjC⟩,?_⟩
  intro i hi
  by_cases he : high i = o i
  · exact Finset.mem_union_left _ (hs (Finset.mem_filter.mpr ⟨hi,he⟩))
  · have hij : i ≠ j := by rintro rfl; exact he hh
    rw [hrest i hij] at he
    exact Finset.mem_union_right _ (ht (Finset.mem_filter.mpr ⟨hi,he⟩))

private theorem exists_swing {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Cube ι → ℝ) (o : Cube ι) (j : ι) (hn : fourierCoeff f {j} ≠ 0) :
    ∃ low high : Cube ι, low j ≠ o j ∧ high j = o j ∧
      (∀ i, i ≠ j → high i = low i) ∧ f low ≠ f high := by
  classical
  obtain ⟨x, hx⟩ : ∃ x, f (cutToggle j x) ≠ f x := by
    by_contra! h
    let F (x : Cube ι) := f x * character {j} x
    have neg (x : Cube ι) : F (cutToggle j x) = -F x := by
      simp [F, h, cut_toggle_char]
    have he := (cutToggle j).sum_comp F
    simp_rw [neg, Finset.sum_neg_distrib] at he
    apply hn
    rw [coeffAvg (inferInstance : Fintype (Cube ι))]
    change _ * (∑ x, F x) = 0
    rw [show (∑ x, F x) = 0 by linarith only [he], mul_zero]
  have flip : cutToggle j x j ≠ x j := by cases e : x j <;> simp [cutToggle,e]
  by_cases hm : x j = o j
  · refine ⟨cutToggle j x,x,hm ▸ flip,hm,?_,hx⟩
    intro i hi; simp [cutToggle, Ne.symm hi]
  · refine ⟨x,cutToggle j x,hm,third_bit _ _ _ flip hm,?_,hx.symm⟩
    intro i hi; simp [cutToggle, Ne.symm hi]

/-- The desired square-root degree estimate holds for every linear threshold
function, with arbitrary coordinate orientations and with irrelevant bits. -/
theorem threshold_singleton_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Cube ι → ℝ) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (o : Cube ι) (θ : ℝ)
    (hf : ∀ x, f x = if θ ≤ score w o x then -1 else 1) :
    singletonSum f ≤ Real.sqrt (2 * (fourierDegree f : ℝ)) := by
  classical
  let a (i : ι) := fourierCoeff f {i}
  let A := Finset.univ.filter fun i => a i ≠ 0
  have hsum : (∑ i ∈ A, a i) = singletonSum f := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    by_contra hn
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)
  have hc : A.card ≤ 2 * fourierDegree f := by
    by_cases hA : A.Nonempty
    · obtain ⟨j,hj,hm⟩ := Finset.exists_min_image A w hA
      obtain ⟨low,high,hl,hh,hr,hf'⟩ :=
        exists_swing f o j (Finset.mem_filter.mp hj).2
      obtain ⟨s,t,hs,ht,_,hcover⟩ :=
        swing_cover f w hw o θ hf A j hj hm low high hl hh hr hf'
      have cap (v : Finset ι) (h : fourierCoeff f v ≠ 0) : v.card ≤ fourierDegree f :=
        Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
      have := Finset.card_le_card hcover
      have := Finset.card_union_le s t
      have := cap s hs
      have := cap t ht
      omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp hA]
  have hb : IsBoolean f := by
    intro x; rw [hf]; split <;> simp
  have bessel : (∑ i ∈ A, (a i)^2) ≤ 1 := by
    have H := cut_bessel f hb (A.image fun i : ι => ({i} : Finset ι))
    rw [Finset.sum_image] at H
    · exact H
    · intro i _ j _ he; simpa using he
  have cs : (∑ i ∈ A, a i)^2 ≤ (A.card : ℝ) * ∑ i ∈ A, (a i)^2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq A (fun _ => (1 : ℝ)) a
  have H := cs.trans (mul_le_mul_of_nonneg_left bessel (Nat.cast_nonneg A.card))
  rw [hsum, mul_one] at H
  have hc' : (A.card : ℝ) ≤ 2 * (fourierDegree f : ℝ) := by exact_mod_cast hc
  by_contra! h
  have he := mul_self_lt_mul_self (Real.sqrt_nonneg _) h
  nlinarith only [he, H, hc', Real.sq_sqrt (show 0 ≤ 2 * (fourierDegree f : ℝ) by positivity)]

end QuotaFace
```
