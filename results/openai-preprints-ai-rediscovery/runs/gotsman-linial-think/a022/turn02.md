```lean
noncomputable section

private def pcBit (a b : Bool) : ℝ :=
  if a && b then -1 else 1

def pcParity {n : ℕ} (s x : Cube n) : ℝ :=
  ∏ j, pcBit (s j) (x j)

private def pcMove {n : ℕ} (t x : Cube n) : Cube n :=
  fun j => if t j then !(x j) else x j

private def pcEquiv {n : ℕ} (t : Cube n) : Cube n ≃ Cube n where
  toFun := pcMove t
  invFun := pcMove t
  left_inv x := by
    funext j
    cases h : t j <;> simp [pcMove, h]
  right_inv x := by
    funext j
    cases h : t j <;> simp [pcMove, h]

private theorem pcTranslate {n : ℕ} (s t x : Cube n) :
    pcParity s (pcMove t x) = pcParity s t * pcParity s x := by
  unfold pcParity
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  cases ha : s j <;> cases hb : t j <;> cases hc : x j <;>
    norm_num [pcBit, pcMove, ha, hb, hc]

private theorem pcFlip {n : ℕ} (s x : Cube n) (i : Fin n) :
    pcParity s (flipAt i x) = (if s i then -1 else 1) * pcParity s x := by
  classical
  let t : Cube n := fun j => decide (j = i)
  have he : flipAt i x = pcMove t x := by
    funext j
    by_cases h : j = i <;> simp [flipAt, pcMove, t, h]
  rw [he, pcTranslate]
  have hs : pcParity s t = (if s i then -1 else 1) := by
    unfold pcParity
    rw [Finset.prod_eq_single i]
    · cases h : s i <;> simp [pcBit, t, h]
    · intro j _ hj
      simp [pcBit, t, hj]
    · simp
  rw [hs]

private def pcHat {n : ℕ} (v : Cube n → ℝ) (s : Cube n) : ℝ :=
  ∑ x, pcParity s x * v x

private theorem pcSplit {n : ℕ} (v : Cube (n+1) → ℝ) :
    (∑ z, v z) = (∑ x : Cube n, v (Fin.cons false x)) +
      ∑ x : Cube n, v (Fin.cons true x) := by
  rw [← (blockSplitCube n).sum_comp v, Fintype.sum_prod_type, Fintype.sum_bool] <;>
    first | rfl | exact add_comm _ _

private theorem pcCons {n : ℕ} (a b : Bool) (s x : Cube n) :
    pcParity (Fin.cons a s) (Fin.cons b x) = pcBit a b * pcParity s x := by
  simp [pcParity, Fin.prod_univ_succ]

private theorem pcParseval {n : ℕ} (v : Cube n → ℝ) :
    (∑ s, (pcHat v s)^2) = (2 : ℝ)^n * ∑ x, (v x)^2 := by
  induction n with
  | zero => simp [pcHat, pcParity]
  | succ n ih =>
    let v₀ (x : Cube n) := v (Fin.cons false x)
    let v₁ (x : Cube n) := v (Fin.cons true x)
    have h (a : Bool) (s : Cube n) :
        pcHat v (Fin.cons a s) =
          pcBit a false * pcHat v₀ s + pcBit a true * pcHat v₁ s := by
      unfold pcHat
      rw [pcSplit (fun x => pcParity (Fin.cons a s) x * v x)]
      simp only [pcCons, Finset.mul_sum, mul_assoc, v₀, v₁]
    have h₀ (s : Cube n) : pcHat v (Fin.cons false s) = pcHat v₀ s + pcHat v₁ s := by
      simpa [pcBit] using h false s
    have h₁ (s : Cube n) : pcHat v (Fin.cons true s) = pcHat v₀ s - pcHat v₁ s := by
      simpa [pcBit, sub_eq_add_neg] using h true s
    rw [pcSplit (fun s => (pcHat v s)^2)]
    simp_rw [h₀, h₁]
    calc
      _ = 2 * (∑ s, (pcHat v₀ s)^2) + 2 * (∑ s, (pcHat v₁ s)^2) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro s _
        ring
      _ = _ := by
        rw [ih v₀, ih v₁, pcSplit (fun x => (v x)^2), pow_succ]
        dsimp only [v₀, v₁]
        ring

private theorem pcCS {α : Type*} (E : Finset α) (v : α → ℝ) :
    (∑ i ∈ E, v i)^2 ≤ (E.card : ℝ) * ∑ i ∈ E, (v i)^2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq E (fun _ => (1 : ℝ)) v

private theorem pcOdd (z : ℝ) : vcG (-z) = -vcG z := by
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · simp [vcG, thresholdSign, ne_of_lt hz, not_le.mpr hz, le_of_lt (neg_pos.mpr hz)]
  · norm_num [vcG]
  · simp [vcG, thresholdSign, ne_of_gt hz, hz.le, not_le.mpr (neg_lt_zero.mpr hz)]

private theorem pcEdge (a b : ℝ) :
    (if thresholdSign a ≠ thresholdSign b then (1 : ℝ) else 0) =
      (thresholdSign a - thresholdSign b)/2 * vcG ((a-b)/2) := by
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · simp [thresholdSign, ha, hb]
  · have h : 0 < (a-b)/2 := by linarith
    norm_num [vcG, thresholdSign, ha, hb, ne_of_gt h, h.le]
  · have h : (a-b)/2 < 0 := by linarith
    norm_num [vcG, thresholdSign, ha, hb, ne_of_lt h, not_le.mpr h]
  · simp [thresholdSign, ha, hb]

private theorem pcFlux {n : ℕ} (q : Cube n → ℝ) (i : Fin n) :
    ((sensitiveVertices (fun x => thresholdSign (q x)) i).card : ℝ) =
      ∑ x, thresholdSign (q x) * vcG ((q x - q (flipAt i x))/2) := by
  classical
  let f (x : Cube n) := thresholdSign (q x)
  let H (x : Cube n) := vcG ((q x - q (flipAt i x))/2)
  have back (x : Cube n) : flipAt i (flipAt i x) = x := by
    funext j
    by_cases h : j = i <;> simp [flipAt, h]
  let e : Cube n ≃ Cube n := ⟨flipAt i, flipAt i, back, back⟩
  have hs : (∑ x, f (flipAt i x) * H (flipAt i x)) = ∑ x, f x * H x :=
    e.sum_comp (fun x => f x * H x)
  have hp (x : Cube n) :
      (if f x ≠ f (flipAt i x) then (1 : ℝ) else 0) =
        (f x * H x + f (flipAt i x) * H (flipAt i x))/2 := by
    have hh : H (flipAt i x) = -H x := by
      dsimp only [H]
      rw [back, show (q (flipAt i x) - q x)/2 = -((q x - q (flipAt i x))/2) by ring, pcOdd]
    rw [hh]
    change (if thresholdSign (q x) ≠ thresholdSign (q (flipAt i x)) then (1 : ℝ) else 0) = _
    rw [pcEdge]
    dsimp only [H, f]
    ring
  calc
    _ = ∑ x : Cube n, (if f x ≠ f (flipAt i x) then (1 : ℝ) else 0) := by
      have count (E : Finset (Cube n)) : (E.card : ℝ) = ∑ _x ∈ E, (1 : ℝ) := by simp
      change ((Finset.univ.filter (fun x : Cube n => f x ≠ f (flipAt i x))).card : ℝ) = _
      rw [count, Finset.sum_filter]
    _ = ∑ x, f x * H x := by
      simp_rw [hp]
      rw [← Finset.sum_div, Finset.sum_add_distrib, hs]
      ring

private theorem pcShiftZero {n : ℕ} (H : Cube n → ℝ) (u t : Cube n) (z : ℝ)
    (hz : z = 1 ∨ z = -1) (hne : pcParity u t ≠ z)
    (hH : ∀ x, H (pcMove t x) = z * H x) : pcHat H u = 0 := by
  have he := (pcEquiv t).sum_comp (fun x => pcParity u x * H x)
  change (∑ x, pcParity u (pcMove t x) * H (pcMove t x)) = pcHat H u at he
  simp_rw [pcTranslate, hH] at he
  have he' : (pcParity u t * z) * pcHat H u = pcHat H u := by
    calc
      _ = ∑ x, (pcParity u t * pcParity u x) * (z * H x) := by
        unfold pcHat
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        ring
      _ = _ := he
  have hprod : pcParity u t * z ≠ 1 := by
    intro heq
    apply hne
    rcases hz with rfl | rfl <;> linarith only [heq]
  have hzero : (pcParity u t * z - 1) * pcHat H u = 0 := by
    linear_combination he'
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hprod)

private theorem pcSynthesisEnergy {n : ℕ} {I : Type*} [Fintype I]
    (H : I → Cube n → ℝ) (k : ℕ) (hunit : ∀ i x, (H i x)^2 ≤ 1)
    (hk : ∀ u : Cube n, ∃ E : Finset I, E.card ≤ k ∧
      ∀ i : I, i ∉ E → pcHat (H i) u = 0) :
    (∑ x : Cube n, (∑ i, H i x)^2) ≤
      (k : ℝ) * ((Fintype.card I : ℝ) * (2 : ℝ)^n) := by
  classical
  let V (x : Cube n) := ∑ i, H i x
  have hV (u : Cube n) : pcHat V u = ∑ i, pcHat (H i) u := by
    simp only [pcHat, V, Finset.mul_sum]
    exact Finset.sum_comm
  have hfreq (u : Cube n) :
      (pcHat V u)^2 ≤ (k : ℝ) * ∑ i, (pcHat (H i) u)^2 := by
    obtain ⟨E, hEk, hoff⟩ := hk u
    have hsub : (∑ i ∈ E, pcHat (H i) u) = ∑ i, pcHat (H i) u :=
      Finset.sum_subset (Finset.subset_univ E) (fun i _ hi => hoff i hi)
    rw [hV, ← hsub]
    apply (pcCS E (fun i => pcHat (H i) u)).trans
    apply mul_le_mul (show (E.card : ℝ) ≤ k by exact_mod_cast hEk)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E)
        (fun i _ _ => sq_nonneg (pcHat (H i) u)))
      (Finset.sum_nonneg fun i _ => sq_nonneg _) (by positivity)
  have hN : 0 < (2 : ℝ)^n := by positivity
  have henergy : (∑ x, (V x)^2) ≤ (k : ℝ) * ∑ i, ∑ x, (H i x)^2 := by
    apply (mul_le_mul_iff_of_pos_left hN).mp
    calc
      _ = ∑ u, (pcHat V u)^2 := (pcParseval V).symm
      _ ≤ ∑ u, (k : ℝ) * ∑ i, (pcHat (H i) u)^2 :=
        Finset.sum_le_sum fun u _ => hfreq u
      _ = (k : ℝ) * ∑ i, ∑ u, (pcHat (H i) u)^2 := by
        rw [← Finset.mul_sum]
        congr 1
        exact Finset.sum_comm
      _ = _ := by
        simp_rw [pcParseval]
        rw [← Finset.mul_sum]
        ring
  have htot : (∑ i, ∑ x, (H i x)^2) ≤ (Fintype.card I : ℝ) * (2 : ℝ)^n := by
    calc
      _ ≤ ∑ _i : I, ∑ _x : Cube n, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun x _ => hunit i x
      _ = _ := by simp [Cube, Fintype.card_pi]
  exact henergy.trans (mul_le_mul_of_nonneg_left htot (Nat.cast_nonneg k))

theorem parityCongestionBound {n : ℕ} {J : Type*} [Fintype J]
    (a : J → ℝ) (s : J → Cube n) (b : ℝ) (k : ℕ)
    (hk : ∀ u : Cube n, ∃ E : Finset (Fin n), E.card ≤ k ∧
      ∀ i : Fin n, i ∉ E → ∃ (t : Cube n) (z : ℝ),
        (z = 1 ∨ z = -1) ∧ pcParity u t ≠ z ∧
        ∀ j : J, s j i = true → pcParity (s j) t = z) :
    averageSensitivity (fun x => thresholdSign (b + ∑ j, a j * pcParity (s j) x)) ≤
      Real.sqrt ((k : ℝ) * n) := by
  classical
  let q (x : Cube n) := b + ∑ j, a j * pcParity (s j) x
  let f (x : Cube n) := thresholdSign (q x)
  let L (i : Fin n) (x : Cube n) := ∑ j, if s j i then a j * pcParity (s j) x else 0
  let H (i : Fin n) (x : Cube n) := vcG (L i x)
  let V (x : Cube n) := ∑ i, H i x
  have hd (i : Fin n) (x : Cube n) : (q x - q (flipAt i x))/2 = L i x := by
    have h : (∑ j, (a j * pcParity (s j) x - a j * pcParity (s j) (flipAt i x))) =
        2 * L i x := by
      dsimp only [L]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [pcFlip]
      cases he : s j i <;> simp [he] <;> ring
    rw [Finset.sum_sub_distrib] at h
    dsimp only [q]
    linarith only [h]
  have hrow (i : Fin n) :
      ((sensitiveVertices f i).card : ℝ) = ∑ x, f x * H i x := by
    simpa only [f, H, hd] using pcFlux q i
  have hflux : averageSensitivity f = (∑ x, f x * V x)/(2 : ℝ)^n := by
    unfold averageSensitivity
    simp_rw [hrow]
    rw [← Finset.sum_div]
    congr 1
    simp only [V, Finset.mul_sum]
    exact Finset.sum_comm
  have hunit (i : Fin n) (x : Cube n) : (H i x)^2 ≤ 1 := by
    simp only [H, vcG, thresholdSign]
    split_ifs <;> norm_num
  have hsupport (u : Cube n) : ∃ E : Finset (Fin n), E.card ≤ k ∧
      ∀ i : Fin n, i ∉ E → pcHat (H i) u = 0 := by
    obtain ⟨E, hEk, hE⟩ := hk u
    refine ⟨E, hEk, ?_⟩
    intro i hi
    obtain ⟨t, z, hz, hne, ht⟩ := hE i hi
    have hL (x : Cube n) : L i (pcMove t x) = z * L i x := by
      dsimp only [L]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      cases hj : s j i with
      | false => simp [hj]
      | true => simp [hj, pcTranslate, ht j hj, mul_left_comm]
    apply pcShiftZero (H i) u t z hz hne
    intro x
    dsimp only [H]
    rw [hL]
    rcases hz with rfl | rfl <;> simp [pcOdd]
  have henergy : (∑ x, (V x)^2) ≤ (k : ℝ) * ((n : ℝ) * (2 : ℝ)^n) := by
    simpa only [V, Fintype.card_fin] using pcSynthesisEnergy H k hunit hsupport
  have hN : 0 < (2 : ℝ)^n := by positivity
  have hcard : (Fintype.card (Cube n) : ℝ) = (2 : ℝ)^n := by
    simp [Cube, Fintype.card_pi]
  have hf (x : Cube n) : (f x)^2 = 1 := by
    simp only [f, thresholdSign]
    split_ifs <;> norm_num
  have hcs := pcCS Finset.univ (fun x : Cube n => f x * V x)
  simp only [Finset.card_univ, hcard, mul_pow, hf, one_mul] at hcs
  have hb := mul_le_mul_of_nonneg_left henergy hN.le
  change averageSensitivity f ≤ _
  rw [hflux, div_le_iff₀ hN]
  apply (le_abs_self _).trans
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hN.le)).mp
  rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity)]
  nlinarith only [hcs, hb]

private theorem pcProductMove {n : ℕ} {J : Type*} (t : J → Cube n) (E : Finset J) :
    ∃ v : Cube n, ∀ u : Cube n, pcParity u v = ∏ j ∈ E, pcParity u (t j) := by
  classical
  induction E using Finset.induction_on with
  | empty => exact ⟨fun _ => false, fun u => by simp [pcParity, pcBit]⟩
  | @insert j E hj ih =>
    obtain ⟨v, hv⟩ := ih
    exact ⟨pcMove (t j) v, fun u => by rw [pcTranslate, hv, Finset.prod_insert hj]⟩

/-- If each monomial sign can be flipped leaving the other monomial signs fixed,
then the bound is `sqrt (d*n)`, regardless of overlaps among the supports. -/
theorem independentlyFlippableParityBound {n : ℕ} {J : Type*} [Fintype J]
    (a : J → ℝ) (s : J → Cube n) (b : ℝ) (d : ℕ)
    (hd : ∀ j, (Finset.univ.filter (fun i : Fin n => s j i = true)).card ≤ d)
    (hflip : ∀ j, ∃ t : Cube n, pcParity (s j) t = -1 ∧
      ∀ l : J, l ≠ j → pcParity (s l) t = 1) :
    averageSensitivity (fun x => thresholdSign (b + ∑ j, a j * pcParity (s j) x)) ≤
      Real.sqrt ((d : ℝ) * n) := by
  classical
  choose t hself hother using hflip
  apply parityCongestionBound a s b d
  intro u
  by_cases hu : ∃ j, pcParity u (t j) ≠ 1
  · obtain ⟨j, hj⟩ := hu
    refine ⟨Finset.univ.filter (fun i : Fin n => s j i = true), hd j, ?_⟩
    intro i hi
    refine ⟨t j, 1, Or.inl rfl, hj, ?_⟩
    intro l hl
    apply hother j l
    rintro rfl
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩)
  · have hu' (j : J) : pcParity u (t j) = 1 := by
      by_contra hj
      exact hu ⟨j, hj⟩
    obtain ⟨v, hv⟩ := pcProductMove t Finset.univ
    have htriv : pcParity u v = 1 := by simp [hv, hu']
    refine ⟨∅, by simp, ?_⟩
    intro i _
    refine ⟨v, -1, Or.inr rfl, by norm_num [htriv], ?_⟩
    intro j _
    rw [hv, Finset.prod_eq_single j]
    · exact hself j
    · intro l _ hl
      exact hother l j (Ne.symm hl)
    · simp

end
```
