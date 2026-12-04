```lean
namespace OddPalette

private theorem expandAt {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) (x : Cube ι) :
    f x = ∑ s : Finset ι, fourierCoeff f s * character s x := by
  classical
  have kernel (y : Cube ι) :
      (∑ s : Finset ι, character s y * character s x) =
        if y = x then (Fintype.card (Cube ι) : ℝ) else 0 := by
    calc
      _ = ∑ s ∈ (Finset.univ : Finset ι).powerset,
          ∏ i ∈ s, (sign (y i) * sign (x i)) := by
            simp [character, Finset.prod_mul_distrib]
      _ = ∏ i : ι, (1 + sign (y i) * sign (x i)) := (Finset.prod_one_add _).symm
      _ = _ := by
        by_cases h : y = x
        · subst y
          norm_num [pack_sign_sq, Cube]
        · rw [if_neg h]
          obtain ⟨i, hi⟩ : ∃ i, y i ≠ x i := by
            by_contra! he
            exact h (funext he)
          apply Finset.prod_eq_zero (Finset.mem_univ i)
          cases hy : y i <;> cases hx : x i <;> simp_all [sign]
  let c : ℝ := (Fintype.card (Cube ι) : ℝ)⁻¹
  symm
  calc
    _ = ∑ s : Finset ι, ∑ y : Cube ι,
        (c * f y) * (character s y * character s x) := by
          apply Finset.sum_congr rfl
          intro s _
          rw [coeffAvg (inferInstance : Fintype (Cube ι)), average]
          simp only [c, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    _ = ∑ y : Cube ι, (c * f y) * ∑ s : Finset ι, character s y * character s x := by
          rw [Finset.sum_comm]
          simp only [Finset.mul_sum]
    _ = (c * f x) * (Fintype.card (Cube ι) : ℝ) := by
          simp_rw [kernel]
          simp [mul_ite]
    _ = f x := by
          have hc : (Fintype.card (Cube ι) : ℝ) ≠ 0 := by positivity
          dsimp [c]
          field_simp [hc]

private theorem readFlip {κ : Type*} (B : Finset κ) (g : Cube κ → Bool)
    (loc : ∀ x y : Cube κ, (∀ j ∈ B, x j = y j) → g x = g y)
    (odd : ∀ x : Cube κ, g (fun j => !(x j)) = !(g x))
    (M x : Cube κ) (b : Bool) (hm : ∀ j ∈ B, M j = b) :
    sign (g (delayReflect M x)) = sign b * sign (g x) := by
  cases b with
  | false =>
    have he : g (delayReflect M x) = g x :=
      loc _ _ fun j hj => by simp [delayReflect, hm j hj]
    simp [he, sign]
  | true =>
    have he : g (delayReflect M x) = g (fun j => !(x j)) :=
      loc _ _ fun j hj => by simp [delayReflect, hm j hj]
    rw [he, odd x]
    cases h : g x <;> norm_num [sign]

private theorem score_on {κ : Type*} [Fintype κ] [DecidableEq κ]
    (U : Finset κ) (v : κ → ℝ) (F : Cube κ → ℝ) :
    average (fun x => F x * ∑ j ∈ U, v j * sign (x j)) =
      ∑ j ∈ U, v j * fourierCoeff F {j} := by
  calc
    _ = average (fun x => ∑ j ∈ U, v j * (F x * sign (x j))) := by
      apply congrArg average
      funext x
      simp [Finset.mul_sum, mul_left_comm]
    _ = _ := by
      rw [cut_avg_sum U (fun j x => v j * (F x * sign (x j)))]
      apply Finset.sum_congr rfl
      intro j _
      rw [cut_avg_scale, coeffAvg (inferInstance : Fintype (Cube κ))]
      simp [character]

theorem weighted_compression {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (f : Cube ι → ℝ) (hf : IsBoolean f)
    (B : ι → Finset κ) (g : ι → Cube κ → Bool)
    (loc : ∀ i (x y : Cube κ), (∀ j ∈ B i, x j = y j) → g i x = g i y)
    (odd : ∀ i (x : Cube κ), g i (fun j => !(x j)) = !(g i x))
    (sep : ∀ s : Finset ι, fourierCoeff f s ≠ 0 → Odd s.card → 3 ≤ s.card →
      ∀ j : κ, ∃ u : Finset ι, u ⊆ s ∧ Odd u.card ∧
        (∀ i ∈ u, j ∉ B i) ∧
        (∀ i ∈ u, ∀ a ∈ s, a ∉ u → Disjoint (B i) (B a)))
    (v : κ → ℝ) :
    |∑ i, fourierCoeff f {i} * (∑ j, v j * fourierCoeff (fun x => sign (g i x)) {j})| ≤
      average (fun x : Cube κ => |∑ j, v j * sign (x j)|) := by
  classical
  let Y (x : Cube κ) : Cube ι := fun i => g i x
  let F (x : Cube κ) : ℝ := f (Y x)
  have kill (s : Finset ι) (j : κ) (M : Cube κ) (t : Cube ι)
      (hm : ∀ i ∈ s, ∀ k ∈ B i, M k = t i)
      (hs : character s t * sign (M j) = -1) :
      fourierCoeff (fun x => character s (Y x)) {j} = 0 := by
    let G (x : Cube κ) := character s (Y x) * sign (x j)
    have hch (x : Cube κ) :
        character s (Y (delayReflect M x)) = character s t * character s (Y x) := by
      unfold character
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i hi =>
        readFlip (B i) (g i) (loc i) (odd i) M x (t i) (hm i hi)
    have hbit (x : Cube κ) : sign (delayReflect M x j) = sign (M j) * sign (x j) := by
      cases h : M j <;> cases k : x j <;> norm_num [delayReflect, h, k, sign]
    have hG (x : Cube κ) : G (delayReflect M x) = -G x := by
      dsimp only [G]
      rw [hch, hbit]
      calc
        _ = (character s t * sign (M j)) * (character s (Y x) * sign (x j)) := by ring
        _ = _ := by rw [hs]; ring
    have hh := (delayReflect M).sum_comp G
    simp_rw [hG, Finset.sum_neg_distrib] at hh
    have hz : ∑ x, G x = 0 := by linarith only [hh]
    rw [coeffAvg (inferInstance : Fintype (Cube κ)), average]
    simpa only [G, character, Finset.prod_singleton, mul_zero] using
      congrArg (fun z : ℝ => (Fintype.card (Cube κ) : ℝ)⁻¹ * z) hz
  have vanish (s : Finset ι) (hs : fourierCoeff f s ≠ 0) (h1 : s.card ≠ 1) (j : κ) :
      fourierCoeff (fun x => character s (Y x)) {j} = 0 := by
    rcases Nat.even_or_odd s.card with he | ho
    · apply kill s j (fun _ => true) (fun _ => true) (by simp)
      change (∏ _i ∈ s, sign true) * sign true = -1
      rw [Finset.prod_const, pack_sign_pow, if_pos he]
      norm_num [sign]
    · have h3 : 3 ≤ s.card := by obtain ⟨k, hk⟩ := ho; omega
      obtain ⟨u, hus, huo, hj, hd⟩ := sep s hs ho h3 j
      let V := u.biUnion B
      let M (k : κ) := decide (k ∈ V)
      let t (i : ι) := decide (i ∈ u)
      have hjV : j ∉ V := by
        intro h
        obtain ⟨i, hi, hji⟩ := Finset.mem_biUnion.mp h
        exact hj i hi hji
      apply kill s j M t
      · intro i hi k hk
        by_cases hu : i ∈ u
        · have hv : k ∈ V := Finset.mem_biUnion.mpr ⟨i, hu, hk⟩
          simp [M, t, hv, hu]
        · have hv : k ∉ V := by
            intro h
            obtain ⟨a, ha, hka⟩ := Finset.mem_biUnion.mp h
            exact Finset.disjoint_left.mp (hd a ha i hi hu) hka hk
          simp [M, t, hv, hu]
      · have hp : character s t = ∏ _i ∈ u, sign true := by
          calc
            _ = ∏ i ∈ u, sign (t i) :=
              (Finset.prod_subset hus (fun i _ hi => by simp [t, hi, sign])).symm
            _ = _ := Finset.prod_congr rfl fun i hi => by simp [t, hi]
        have hn : ¬ Even u.card := by
          obtain ⟨a, ha⟩ := huo
          rintro ⟨b, hb⟩
          omega
        rw [hp, Finset.prod_const, pack_sign_pow, if_neg hn]
        norm_num [sign, M, hjV]
  have hF : F = fun x => ∑ s : Finset ι, fourierCoeff f s * character s (Y x) :=
    funext fun x => expandAt f (Y x)
  have hc (j : κ) : fourierCoeff F {j} =
      ∑ i : ι, fourierCoeff f {i} * fourierCoeff (fun x => sign (g i x)) {j} := by
    rw [hF, pack_coeff_sum]
    simp only [pack_coeff_scale]
    let term (s : Finset ι) := fourierCoeff f s * fourierCoeff (fun x => character s (Y x)) {j}
    let e : ι ↪ Finset ι := ⟨fun i => {i}, by intro i a h; simpa using h⟩
    change (∑ s, term s) = _
    calc
      _ = ∑ s ∈ Finset.univ.map e, term s := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro s _ hn
        have h1 : s.card ≠ 1 := by
          intro h
          obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h
          exact hn (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, hi.symm⟩)
        by_cases hs : fourierCoeff f s = 0
        · simp [term, hs]
        · simp [term, vanish s hs h1 j]
      _ = _ := by
        rw [Finset.sum_map]
        change (∑ i : ι, fourierCoeff f {i} *
          fourierCoeff (fun x => character ({i} : Finset ι) (Y x)) {j}) = _
        simp only [character, Finset.prod_singleton, Y]
  let score (x : Cube κ) := ∑ j, v j * sign (x j)
  have heq : (∑ i, fourierCoeff f {i} *
      (∑ j, v j * fourierCoeff (fun x => sign (g i x)) {j})) =
      average (fun x => F x * score x) := by
    rw [show average (fun x => F x * score x) = ∑ j, v j * fourierCoeff F {j} from
      score_on Finset.univ v F]
    simp_rw [hc]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hab (x : Cube κ) : |F x * score x| = |score x| := by
    rcases hf (Y x) with h | h <;> simp [F, h]
  rw [heq]
  change |(Fintype.card (Cube κ) : ℝ)⁻¹ * ∑ x, F x * score x| ≤
    (Fintype.card (Cube κ) : ℝ)⁻¹ * ∑ x, |score x|
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (Fintype.card (Cube κ) : ℝ)⁻¹)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => (hab x).le)

private theorem outside_coeff {κ : Type*} [Fintype κ] [DecidableEq κ]
    (B : Finset κ) (F : Cube κ → ℝ)
    (loc : ∀ x y : Cube κ, (∀ k ∈ B, x k = y k) → F x = F y)
    {j : κ} (hj : j ∉ B) : fourierCoeff F {j} = 0 := by
  let G (x : Cube κ) := F x * sign (x j)
  have hloc (x : Cube κ) : F (cutToggle j x) = F x := by
    apply loc
    intro k hk
    have hn : j ≠ k := by rintro rfl; exact hj hk
    simp [cutToggle, hn]
  have hG (x : Cube κ) : G (cutToggle j x) = -(G x) := by
    dsimp only [G]
    rw [hloc, cut_toggle_sign]
    simp
  have hh := (cutToggle j).sum_comp G
  simp_rw [hG, Finset.sum_neg_distrib] at hh
  have hz : ∑ x, G x = 0 := by linarith only [hh]
  rw [coeffAvg (inferInstance : Fintype (Cube κ)), average]
  simpa only [G, character, Finset.prod_singleton, mul_zero] using
    congrArg (fun z : ℝ => (Fintype.card (Cube κ) : ℝ)⁻¹ * z) hz

private noncomputable def vote (t : ℝ) (tie : Bool) : Bool :=
  if t = 0 then tie else decide (t < 0)

private theorem vote_neg (t : ℝ) (b : Bool) : vote (-t) (!b) = !(vote t b) := by
  rcases lt_trichotomy t 0 with h | h | h
  · simp [vote, h.ne, h, not_lt.mpr h.le]
  · simp [vote, h]
  · simp [vote, h.ne', h, not_lt.mpr h.le]

private theorem vote_gain (t : ℝ) (b : Bool) : sign (vote t b) * t = |t| := by
  rcases lt_trichotomy t 0 with h | h | h
  · simp [vote, sign, h.ne, h, abs_of_neg h]
  · simp [h]
  · simp [vote, sign, h.ne', not_lt.mpr h.le, abs_of_pos h]

/-- Optimizing each local odd read gives a certificate depending only on the
sets of auxiliary signs, not on any chosen substitution functions. -/
theorem overlap_score_bound {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (f : Cube ι → ℝ) (hf : IsBoolean f) (B : ι → Finset κ)
    (hne : ∀ i, (B i).Nonempty)
    (sep : ∀ s : Finset ι, fourierCoeff f s ≠ 0 → Odd s.card → 3 ≤ s.card →
      ∀ j : κ, ∃ u : Finset ι, u ⊆ s ∧ Odd u.card ∧
        (∀ i ∈ u, j ∉ B i) ∧
        (∀ i ∈ u, ∀ a ∈ s, a ∉ u → Disjoint (B i) (B a)))
    (v : κ → ℝ) :
    (∑ i, |fourierCoeff f {i}| *
      average (fun x : Cube κ => |∑ j ∈ B i, v j * sign (x j)|)) ≤
      average (fun x : Cube κ => |∑ j, v j * sign (x j)|) := by
  classical
  let a (i : ι) := fourierCoeff f {i}
  let p (i : ι) (x : Cube κ) := ∑ j ∈ B i, v j * sign (x j)
  let k (i : ι) := (hne i).choose
  let g (i : ι) (x : Cube κ) := vote (a i * p i x) (x (k i))
  have loc (i : ι) (x y : Cube κ) (h : ∀ j ∈ B i, x j = y j) : g i x = g i y := by
    have hp : p i x = p i y := Finset.sum_congr rfl fun j hj => by rw [h j hj]
    dsimp only [g]
    rw [hp, h (k i) (hne i).choose_spec]
  have sn (b : Bool) : sign (!b) = -sign b := by cases b <;> norm_num [sign]
  have odd (i : ι) (x : Cube κ) : g i (fun j => !(x j)) = !(g i x) := by
    have hp : p i (fun j => !(x j)) = -p i x := by simp [p, sn, Finset.sum_neg_distrib]
    dsimp only [g]
    rw [hp, mul_neg, vote_neg]
  have row (i : ι) :
      a i * (∑ j, v j * fourierCoeff (fun x => sign (g i x)) {j}) =
        |a i| * average (fun x => |p i x|) := by
    let F (x : Cube κ) := sign (g i x)
    have hr : (∑ j, v j * fourierCoeff F {j}) =
        ∑ j ∈ B i, v j * fourierCoeff F {j} := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      rw [outside_coeff (B i) F (fun x y h => congrArg sign (loc i x y h)) hj, mul_zero]
    change a i * (∑ j, v j * fourierCoeff F {j}) = _
    rw [hr, ← score_on (B i) v F]
    change a i * average (fun x => F x * p i x) = _
    rw [← cut_avg_scale (a i) (fun x => F x * p i x),
      ← cut_avg_scale |a i| (fun x => |p i x|)]
    apply congrArg average
    funext x
    calc
      _ = sign (vote (a i * p i x) (x (k i))) * (a i * p i x) := by
        dsimp only [F, g]
        ring
      _ = _ := (vote_gain _ _).trans (abs_mul _ _)
  have H := weighted_compression f hf B g loc odd sep v
  change |∑ i, a i * (∑ j, v j * fourierCoeff (fun x => sign (g i x)) {j})| ≤ _ at H
  simp_rw [row] at H
  exact (le_abs_self _).trans H

end OddPalette
```
