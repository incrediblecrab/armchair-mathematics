```lean
namespace SpectralDiscount

/-- The nonlinear part left after applying the weighted cube operator `I - Δ_w`. -/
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
        simp [pack_sign_sq, Cube]
      · rw [if_neg h]
        obtain ⟨i, hi⟩ : ∃ i, y i ≠ x i := by
          by_contra! hn
          exact h (funext hn)
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        cases ha : y i <;> cases hb : x i <;> norm_num [sign, ha, hb] at hi ⊢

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
      by_cases hi : i ∈ s <;> simp [hi] <;> ring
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
      simp_rw [splitTerm]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sw, remEq]
      simp [a, c]

/-- At the maximizing corner of an affine minorant, a negative output of large
weighted sensitivity forces a drop of the affine function at every pivotal neighbor. -/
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
        simp only [if_pos rfl, ← aligned i]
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

/-- A dimension-free stability bound for an affine weighted spectral layer.
In particular, if every supported nonlinear mask has weight exactly one, the
error is zero. For spectrum on levels `0,1,k`, taking all weights `1/k` gives
`|E f| + (1 - 1/k) ∑ᵢ |f̂({i})| ≤ 1`. -/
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
    dsimp only at hs
    have hd : |u * defect f w x| ≤ E := by simpa [abs_mul, hau] using herr x
    have hl := (abs_le.mp hd).1
    rw [lap, lin, ← huc]
    dsimp only [F]
    nlinarith only [hs, hl]
  have result := peak F hF w hw₀ hw₁ |c| E (abs_nonneg _) hE (fun i => u * a i) below
  have ab (i : Fin n) : |u * a i| = (1 - w i) * |fourierCoeff f {i}| := by
    simp only [a, abs_mul, hau, one_mul, abs_of_nonneg (sub_nonneg.mpr (hw₁ i))]
  simpa only [ab, c] using result

end SpectralDiscount
```
