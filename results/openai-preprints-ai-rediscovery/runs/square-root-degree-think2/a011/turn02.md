```lean
namespace SpectralDiscount

noncomputable def defect {n : ℕ} (f : Cube (Fin n) → ℝ) (w : Fin n → ℝ)
    (x : Cube (Fin n)) : ℝ :=
  ∑ s ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun s => 2 ≤ s.card),
    (1 - ∑ i ∈ s, w i) * (fourierCoeff f s * character s x)

private theorem kernel {n : ℕ} (y x : Cube (Fin n)) :
    (∑ s : Finset (Fin n), character s y * character s x) =
      if y = x then (Fintype.card (Cube (Fin n)) : ℝ) else 0 := by
  classical
  have he : (∏ i : Fin n, (1 + sign (y i) * sign (x i))) =
      ∑ s ∈ (Finset.univ : Finset (Fin n)).powerset,
        ∏ i ∈ s, (sign (y i) * sign (x i)) := Finset.prod_one_add _
  have hu : (Finset.univ : Finset (Fin n)).powerset = Finset.univ := by
    ext s
    simp
  rw [hu] at he
  calc
    _ = ∏ i : Fin n, (1 + sign (y i) * sign (x i)) := by
      simpa only [character, Finset.prod_mul_distrib] using he.symm
    _ = _ := by
      by_cases h : y = x
      · subst y
        norm_num [pack_sign_sq, Cube]
      · rw [if_neg h]
        obtain ⟨i, hi⟩ : ∃ i, y i ≠ x i := by
          by_contra! hn
          exact h (funext hn)
        have bit (b c : Bool) (hne : b ≠ c) : 1 + sign b * sign c = 0 := by
          cases b <;> cases c <;> first | exact (hne rfl).elim | norm_num [sign]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (bit _ _ hi)

private theorem recover {n : ℕ} (f : Cube (Fin n) → ℝ) (x : Cube (Fin n)) :
    (∑ s : Finset (Fin n), fourierCoeff f s * character s x) = f x := by
  classical
  let N : ℝ := Fintype.card (Cube (Fin n))
  have hN : N ≠ 0 := by dsimp [N]; positivity
  calc
    _ = ∑ s : Finset (Fin n), N⁻¹ *
          ∑ y : Cube (Fin n), f y * (character s y * character s x) := by
      apply Finset.sum_congr rfl
      intro s _
      rw [coeffAvg (inferInstance : Fintype (Cube (Fin n))), average]
      dsimp only [N]
      rw [mul_assoc, Finset.sum_mul]
      simp only [mul_assoc]
    _ = N⁻¹ * ∑ y : Cube (Fin n), f y *
          ∑ s : Finset (Fin n), character s y * character s x := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = f x := by
      simp_rw [kernel]
      change N⁻¹ * (∑ y, f y * (if y = x then N else 0)) = f x
      simp [mul_ite] <;> field_simp [hN]

private theorem spectral {n : ℕ} (f : Cube (Fin n) → ℝ) (w : Fin n → ℝ)
    (x : Cube (Fin n)) :
    f x - (∑ i, w i * (f x - f (cutToggle i x))) / 2 =
      fourierCoeff f ∅ +
        (∑ i, ((1 - w i) * fourierCoeff f {i}) * sign (x i)) + defect f w x := by
  classical
  let c := fourierCoeff f
  let t (s : Finset (Fin n)) := ∑ i ∈ s, w i
  have eigen (s : Finset (Fin n)) :
      (∑ i, w i * (character s x - character s (cutToggle i x))) =
        2 * t s * character s x := by
    have pt (i : Fin n) : w i * (character s x - character s (cutToggle i x)) =
        if i ∈ s then w i * (2 * character s x) else 0 := by
      rw [cut_toggle_char]
      split_ifs <;> ring
    simp_rw [pt]
    have hs : Finset.univ.filter (fun i => i ∈ s) = s := by ext; simp
    rw [← Finset.sum_filter, hs, ← Finset.sum_mul]
    dsimp only [t]
    ring
  have lap : (∑ i, w i * (f x - f (cutToggle i x))) =
      ∑ s : Finset (Fin n), c s * (2 * t s * character s x) := by
    calc
      _ = ∑ i : Fin n, ∑ s : Finset (Fin n),
          c s * (w i * (character s x - character s (cutToggle i x))) := by
        apply Finset.sum_congr rfl
        intro i _
        have eqn (s : Finset (Fin n)) :
            c s * (w i * (character s x - character s (cutToggle i x))) =
            w i * (c s * character s x - c s * character s (cutToggle i x)) := by ring
        simp only [eqn, ← Finset.mul_sum, Finset.sum_sub_distrib, c, recover]
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro s _
        rw [← Finset.mul_sum, eigen]
  let a (i : Fin n) := ((1 - w i) * c {i}) * sign (x i)
  have splitTerm (s : Finset (Fin n)) :
      (1 - t s) * (c s * character s x) =
        ((if s = ∅ then c ∅ else 0) +
          ∑ i : Fin n, if ({i} : Finset (Fin n)) = s then a i else 0) +
        (if 2 ≤ s.card then (1 - t s) * (c s * character s x) else 0) := by
    by_cases h0 : s = ∅
    · subst s
      simp [t, character]
    by_cases h1 : s.card = 1
    · obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp h1
      simp [t, a, character, mul_assoc]
    · have hn (i : Fin n) : ({i} : Finset (Fin n)) ≠ s := by
        intro e
        apply h1
        rw [← e, Finset.card_singleton]
      have hpos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0)
      have h2 : 2 ≤ s.card := by omega
      simp [h0, hn, h2]
  have sw : (∑ s : Finset (Fin n), ∑ i : Fin n, if {i} = s then a i else 0) =
      ∑ i : Fin n, ∑ s : Finset (Fin n), if {i} = s then a i else 0 :=
    Finset.sum_comm
  have remEq : (∑ s : Finset (Fin n),
      if 2 ≤ s.card then (1 - t s) * (c s * character s x) else 0) = defect f w x := by
    unfold defect
    rw [Finset.sum_filter]
  calc
    _ = ∑ s : Finset (Fin n), (1 - t s) * (c s * character s x) := by
      rw [lap, ← recover f x, div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro s _
      dsimp only [c]
      ring
    _ = _ := by
      rw [Finset.sum_congr rfl (fun (s : Finset (Fin n)) (_ : s ∈ Finset.univ) =>
        splitTerm s)]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sw, remEq]
      simp [a, c]

private theorem peak {n : ℕ} (f : Cube (Fin n) → ℝ) (hf : IsBoolean f)
    (w : Fin n → ℝ) (hw₀ : ∀ i, 0 ≤ w i) (hw₁ : ∀ i, w i ≤ 1)
    (b E : ℝ) (hb : 0 ≤ b) (hE : 0 ≤ E) (a : Fin n → ℝ)
    (hbelow : ∀ y, b + ∑ i, a i * sign (y i) ≤
      f y - (∑ i, w i * (f y - f (cutToggle i y))) / 2 + E) :
    b + ∑ i, |a i| ≤ 1 + 2 * E := by
  classical
  let x : Cube (Fin n) := fun i => decide (a i < 0)
  let M := b + ∑ i, |a i|
  have aligned (i : Fin n) : a i * sign (x i) = |a i| := by
    by_cases hi : a i < 0
    · simp [x, hi, sign, abs_of_neg hi]
    · simp [x, hi, sign, abs_of_nonneg (le_of_not_gt hi)]
  have neighbor (i : Fin n) :
      b + ∑ j, a j * sign (cutToggle i x j) = M - 2 * |a i| := by
    have pt (j : Fin n) : a j * sign (cutToggle i x j) =
        a j * sign (x j) - (if i = j then 2 * |a i| else 0) := by
      rw [cut_toggle_sign]
      by_cases h : i = j
      · subst j
        rw [if_pos (rfl : i = i), if_pos (rfl : i = i), ← aligned i]
        ring
      · simp [h]
    simp_rw [pt]
    rw [Finset.sum_sub_distrib]
    simp [aligned, M] <;> ring
  let piv (y : Cube (Fin n)) := Finset.univ.filter (fun i => f (cutToggle i y) ≠ f y)
  have valueAt (y : Cube (Fin n)) :
      b + ∑ i, a i * sign (y i) ≤ (1 - ∑ i ∈ piv y, w i) * f y + E := by
    have each (i : Fin n) : w i * (f y - f (cutToggle i y)) =
        if f (cutToggle i y) ≠ f y then w i * (2 * f y) else 0 := by
      rcases hf y with hy | hy <;> rcases hf (cutToggle i y) with hz | hz <;>
        norm_num [hy, hz]
    have fold : (∑ i, w i * (f y - f (cutToggle i y))) =
        (∑ i ∈ piv y, w i) * (2 * f y) := by
      simp only [each, ← Finset.sum_filter, ← Finset.sum_mul, piv]
    apply (hbelow y).trans_eq
    rw [fold]
    ring
  have atx : M ≤ (1 - ∑ i ∈ piv x, w i) * f x + E := by
    simpa only [M, aligned] using valueAt x
  by_contra! hbad
  change 1 + 2 * E < M at hbad
  have hneg : f x = -1 := by
    rcases hf x with h | h
    · exact h
    · rw [h, mul_one] at atx
      have hn : 0 ≤ ∑ i ∈ piv x, w i := Finset.sum_nonneg (fun i _ => hw₀ i)
      linarith
  have mass : M + 1 - E ≤ ∑ i ∈ piv x, w i := by
    rw [hneg] at atx
    linarith
  have cap := Finset.sum_le_sum (s := piv x) (fun i _ => hw₁ i)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at cap
  have card₃ : (3 : ℝ) ≤ (piv x).card := by
    have h : (2 : ℝ) < (piv x).card := by linarith
    have hn : 2 < (piv x).card := by exact_mod_cast h
    exact_mod_cast (show 3 ≤ (piv x).card by omega)
  have drop (i : Fin n) (hi : i ∈ piv x) :
      (M - 1 - E) + w i ≤ 2 * |a i| := by
    have hne : f (cutToggle i x) ≠ f x := (Finset.mem_filter.mp hi).2
    have hplus : f (cutToggle i x) = 1 :=
      (hf _).resolve_left (fun h => hne (h.trans hneg.symm))
    have inv : cutToggle i (cutToggle i x) = x := (cutToggle i).left_inv x
    have hm : i ∈ piv (cutToggle i x) := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [inv, hneg, hplus]
      norm_num
    have hw : w i ≤ ∑ j ∈ piv (cutToggle i x), w j :=
      Finset.single_le_sum (f := w) (fun j _ => hw₀ j) hm
    have hp := valueAt (cutToggle i x)
    rw [neighbor i, hplus, mul_one] at hp
    linarith
  have ub : (∑ i ∈ piv x, 2 * |a i|) ≤ ∑ i, 2 * |a i| :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => by positivity)
  have hs := (Finset.sum_le_sum (s := piv x) drop).trans ub
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hs
  have ba : ∑ i, |a i| ≤ M := by dsimp only [M]; linarith
  have prod := mul_nonneg (sub_nonneg.mpr card₃) (show 0 ≤ M - 1 - E by linarith)
  nlinarith only [prod, hs, mass, ba, hbad]

theorem weighted_affine_stability {n : ℕ} (f : Cube (Fin n) → ℝ) (hf : IsBoolean f)
    (w : Fin n → ℝ) (hw₀ : ∀ i, 0 ≤ w i) (hw₁ : ∀ i, w i ≤ 1)
    (E : ℝ) (hE : 0 ≤ E) (herr : ∀ x, |defect f w x| ≤ E) :
    |fourierCoeff f ∅| + (∑ i, (1 - w i) * |fourierCoeff f {i}|) ≤ 1 + 2 * E := by
  classical
  let c := fourierCoeff f ∅
  let a (i : Fin n) := (1 - w i) * fourierCoeff f {i}
  let u : ℝ := if c < 0 then -1 else 1
  let F (x : Cube (Fin n)) := u * f x
  have hu : u = -1 ∨ u = 1 := by dsimp only [u]; split <;> simp
  have hau : |u| = 1 := by rcases hu with h | h <;> norm_num [h]
  have huc : u * c = |c| := by
    by_cases h : c < 0
    · simp [u, h, abs_of_neg h]
    · simp [u, h, abs_of_nonneg (le_of_not_gt h)]
  have hF : IsBoolean F := by
    intro x
    rcases hu with h | h <;> rcases hf x with v | v <;> norm_num [F, h, v]
  have below (x : Cube (Fin n)) :
      |c| + ∑ i, (u * a i) * sign (x i) ≤
        F x - (∑ i, w i * (F x - F (cutToggle i x))) / 2 + E := by
    have lap : (∑ i, w i * (F x - F (cutToggle i x))) =
        u * ∑ i, w i * (f x - f (cutToggle i x)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [F]
      ring
    have lin : (∑ i, (u * a i) * sign (x i)) = u * ∑ i, a i * sign (x i) := by
      simp only [Finset.mul_sum, mul_assoc]
    have h := spectral f w x
    change f x - (∑ i, w i * (f x - f (cutToggle i x))) / 2 =
      c + (∑ i, a i * sign (x i)) + defect f w x at h
    have hs := congrArg (fun z : ℝ => u * z) h
    try dsimp only at hs
    have hd : |u * defect f w x| ≤ E := by simpa [abs_mul, hau] using herr x
    have hl := (abs_le.mp hd).1
    rw [lap, lin, ← huc]
    change u * c + u * (∑ i, a i * sign (x i)) ≤
      u * f x - (u * ∑ i, w i * (f x - f (cutToggle i x))) / 2 + E
    nlinarith only [hs, hl]
  have result := peak F hF w hw₀ hw₁ |c| E (abs_nonneg _) hE (fun i => u * a i) below
  have ab (i : Fin n) : |u * a i| = (1 - w i) * |fourierCoeff f {i}| := by
    simp only [a, abs_mul, hau, one_mul, abs_of_nonneg (sub_nonneg.mpr (hw₁ i))]
  simpa only [ab, c] using result

theorem single_shell_bound {n : ℕ} (f : Cube (Fin n) → ℝ) (hf : IsBoolean f)
    (k : ℕ) (hk : 2 ≤ k)
    (hs : ∀ s : Finset (Fin n), 2 ≤ s.card → fourierCoeff f s ≠ 0 → s.card = k) :
    |fourierCoeff f ∅| + (1 - (k : ℝ)⁻¹) * (∑ i, |fourierCoeff f {i}|) ≤ 1 := by
  classical
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hwin : (k : ℝ)⁻¹ ≤ 1 := by
    rw [← one_div, div_le_iff₀ hkpos, one_mul]
    exact_mod_cast (show 1 ≤ k by omega)
  have he (x : Cube (Fin n)) : defect f (fun _ => (k : ℝ)⁻¹) x = 0 := by
    unfold defect
    apply Finset.sum_eq_zero
    intro s hm
    by_cases hz : fourierCoeff f s = 0
    · simp [hz]
    · have hsk := hs s (Finset.mem_filter.mp hm).2 hz
      simp [hsk, nsmul_eq_mul, hkpos.ne']
  have H := weighted_affine_stability f hf (fun _ => (k : ℝ)⁻¹)
    (fun _ => inv_nonneg.mpr hkpos.le) (fun _ => hwin) 0 le_rfl (fun x => by simp [he x])
  simpa only [← Finset.mul_sum, mul_zero, add_zero] using H

private def placed {n : ℕ} (s : Finset (Fin n)) : Finset (Fin (n+1)) :=
  s.map (Fin.succEmb n)

private theorem pcard {n : ℕ} (s : Finset (Fin n)) : (placed s).card = s.card := by
  simp [placed]

private theorem zero_away {n : ℕ} (s : Finset (Fin n)) : (0 : Fin (n+1)) ∉ placed s := by
  intro h
  obtain ⟨i, _, he⟩ := Finset.mem_map.mp h
  exact Fin.succ_ne_zero i he

private def tag {n : ℕ} (s : Finset (Fin n)) : Finset (Fin (n+1)) :=
  packLift 0 (placed s)

private theorem tag_card {n : ℕ} (s : Finset (Fin n)) :
    (tag s).card = if Even s.card then s.card+1 else s.card := by
  by_cases h : Even s.card <;> simp [tag, packLift, pcard, zero_away, h]

private theorem tag_empty (n : ℕ) : tag (∅ : Finset (Fin n)) = {0} := by
  simp [tag, packLift, placed]

private theorem tag_one {n : ℕ} (i : Fin n) : tag {i} = {i.succ} := by
  simp [tag, packLift, placed]

private theorem tag_inj (n : ℕ) : Function.Injective (@tag n) := by
  have her (s : Finset (Fin n)) : (tag s).erase 0 = placed s := by
    by_cases h : Even (placed s).card <;>
      simp [tag, packLift, h, zero_away, Finset.erase_eq_of_notMem (zero_away s)]
  intro s t e
  have he : placed s = placed t := by
    simpa only [her] using congrArg (fun u : Finset (Fin (n+1)) => u.erase 0) e
  have hm (v : Finset (Fin n)) (i : Fin n) : i.succ ∈ placed v ↔ i ∈ v := by
    change (Fin.succEmb n) i ∈ v.map (Fin.succEmb n) ↔ i ∈ v
    simp
  ext i
  rw [← hm s i, he, hm t i]

private def untwist {n : ℕ} (x : Cube (Fin (n+1))) : Cube (Fin n) :=
  fun i => if x 0 then !(x i.succ) else x i.succ

private theorem tag_character {n : ℕ} (s : Finset (Fin n)) (x : Cube (Fin (n+1))) :
    sign (x 0) * character s (untwist x) = character (tag s) x := by
  have hp (i : Fin n) : sign (untwist x i) = sign (x 0) * sign (x i.succ) := by
    cases a : x 0 <;> cases b : x i.succ <;> norm_num [untwist, sign, a, b]
  have hy : character s (untwist x) = sign (x 0) ^ s.card * character (placed s) x := by
    simp [character, hp, Finset.prod_mul_distrib, placed]
  rw [hy, ← pcard s]
  exact pack_lift_char 0 _ (zero_away s) x

private def gauge {n : ℕ} (f : Cube (Fin n) → ℝ) (x : Cube (Fin (n+1))) : ℝ :=
  sign (x 0) * f (untwist x)

private theorem coeff_gauge {n : ℕ} (f : Cube (Fin n) → ℝ) (T : Finset (Fin (n+1))) :
    fourierCoeff (gauge f) T = ∑ s : Finset (Fin n),
      if tag s = T then fourierCoeff f s else 0 := by
  classical
  have expansion (x : Cube (Fin (n+1))) : gauge f x =
      ∑ s : Finset (Fin n), fourierCoeff f s * character (tag s) x := by
    calc
      _ = sign (x 0) * (∑ s : Finset (Fin n), fourierCoeff f s * character s (untwist x)) :=
        congrArg (sign (x 0) * ·) (recover f (untwist x)).symm
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro s _
        rw [← tag_character]
        ring
  rw [funext expansion, pack_coeff_sum]
  simp only [pack_coeff_scale, pack_coeff_ch, mul_ite, mul_one, mul_zero]

private theorem coeff_tag {n : ℕ} (f : Cube (Fin n) → ℝ) (s : Finset (Fin n)) :
    fourierCoeff (gauge f) (tag s) = fourierCoeff f s := by
  classical
  rw [coeff_gauge]
  simp [(tag_inj n).eq_iff]

/-- One odd nonlinear level after the antipodal lift. Before the lift this
allows both the odd level `k` and its even predecessor. -/
theorem paired_shell_bound {n : ℕ} (f : Cube (Fin n) → ℝ) (hf : IsBoolean f)
    (k : ℕ) (hk : 2 ≤ k) (hs : ∀ s : Finset (Fin n), 2 ≤ s.card →
      fourierCoeff f s ≠ 0 → (if Even s.card then s.card+1 else s.card) = k) :
    (1 - (k : ℝ)⁻¹) * (|fourierCoeff f ∅| + ∑ i, |fourierCoeff f {i}|) ≤ 1 := by
  classical
  have hb : IsBoolean (gauge f) := by
    intro x
    rcases hf (untwist x) with h | h <;> cases e : x 0 <;> norm_num [gauge, sign, h, e]
  have hmask (T : Finset (Fin (n+1))) (ht : 2 ≤ T.card)
      (hn : fourierCoeff (gauge f) T ≠ 0) : T.card = k := by
    by_contra hne
    apply hn
    rw [coeff_gauge]
    apply Finset.sum_eq_zero
    intro s _
    by_cases eq : tag s = T
    · rw [if_pos eq]
      by_contra hc
      have hh := tag_card s
      rw [eq] at hh
      have hsc : 2 ≤ s.card := by
        by_contra! h
        have h01 : s.card = 0 ∨ s.card = 1 := by omega
        rcases h01 with e | e <;> simp [e] at hh <;> omega
      exact hne (hh.trans (hs s hsc hc))
    · exact if_neg eq
  have H := single_shell_bound (gauge f) hb k hk hmask
  have H' := (le_add_of_nonneg_left (abs_nonneg (fourierCoeff (gauge f) ∅))).trans H
  have fzero : fourierCoeff (gauge f) {0} = fourierCoeff f ∅ := by
    simpa only [tag_empty] using coeff_tag f ∅
  have fone (i : Fin n) : fourierCoeff (gauge f) {i.succ} = fourierCoeff f {i} := by
    simpa only [tag_one] using coeff_tag f {i}
  simpa only [Fin.sum_univ_succ, fzero, fone] using H'

theorem cubic_mass {n : ℕ} (f : Cube (Fin n) → ℝ) (hf : IsBoolean f)
    (hd : fourierDegree f ≤ 3) :
    |fourierCoeff f ∅| + (∑ i, |fourierCoeff f {i}|) ≤ 3 / 2 := by
  classical
  have hs (s : Finset (Fin n)) (h : 2 ≤ s.card) (hc : fourierCoeff f s ≠ 0) :
      (if Even s.card then s.card+1 else s.card) = 3 := by
    have hle : s.card ≤ fourierDegree f :=
      Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
    have h23 : s.card = 2 ∨ s.card = 3 := by omega
    rcases h23 with e | e <;> norm_num [e]
  have H := paired_shell_bound f hf 3 (by decide) hs
  norm_num at H
  linarith

end SpectralDiscount
```
