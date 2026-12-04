```lean
namespace ParitySplice

private def mask {ι : Type*} [DecidableEq ι] (r s : Finset ι) : Finset ι :=
  (r \ s) ∪ (s \ r)

private theorem char_mul {ι : Type*} [DecidableEq ι] (r s : Finset ι) (x : Cube ι) :
    character r x * character s x = character (mask r s) x := by
  induction r using Finset.induction_on generalizing s with
  | empty => simp [mask, character]
  | @insert a r ha ih =>
    rw [ch_ins ha]
    by_cases hs : a ∈ s
    · have he : mask (insert a r) s = mask r (s.erase a) := by
        ext b
        by_cases h : b = a <;> simp [mask, h, ha, hs]
      rw [he, ← ih (s.erase a), ch_split hs x]
      cases h : x a <;> simp [sign]
    · have he : mask (insert a r) s = insert a (mask r s) := by
        ext b
        by_cases h : b = a <;> simp [mask, h, ha, hs]
      have hn : a ∉ mask r s := by simp [mask, ha, hs]
      rw [he, ch_ins hn, ← ih s]
      ring

private theorem degree_test {ι : Type*} [Fintype ι] (F : Cube ι → ℝ) (d : ℕ) :
    fourierDegree F ≤ d ↔ ∀ s : Finset ι, d < s.card → fourierCoeff F s = 0 := by
  classical
  constructor
  · intro hd s hs
    by_contra hn
    have hh : s.card ≤ fourierDegree F :=
      Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)
    omega
  · intro h
    apply Finset.sup_le
    intro s hs
    by_contra! hb
    exact (Finset.mem_filter.mp hs).2 (h s hb)

private theorem projection_integral {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Finset (Finset ι)) (p : Cube ι → ℝ)
    (grid : ∀ u : Finset ι, ∃ z : ℤ, (-2 : ℝ)^u.card *
      (∑ s ∈ K, if u ⊆ s then fourierCoeff p s else 0) = (z : ℝ))
    (x : Cube ι) : ∃ z : ℤ, parityChartProj K p x = (z : ℝ) := by
  classical
  let bit (i : ι) : ℤ := if x i then 1 else 0
  let B (u : Finset ι) : ℤ := ∏ i ∈ u, bit i
  have he (i : ι) : sign (x i) = 1 + (-2 : ℝ) * (bit i : ℝ) := by
    cases h : x i <;> norm_num [bit, sign, h]
  have hc (s : Finset ι) : character s x = ∑ u : Finset ι,
      if u ⊆ s then (-2 : ℝ)^u.card * (B u : ℝ) else 0 := by
    have hf : Finset.univ.filter (fun u : Finset ι => u ⊆ s) = s.powerset := by
      ext u
      simp
    rw [← Finset.sum_filter, hf]
    unfold character
    simp_rw [he]
    rw [Finset.prod_one_add]
    apply Finset.sum_congr rfl
    intro u _
    change (∏ i ∈ u, (-2 : ℝ) * (bit i : ℝ)) = _
    rw [Finset.prod_mul_distrib]
    simp [B]
  choose z hz using grid
  refine ⟨∑ u : Finset ι, z u * B u, ?_⟩
  calc
    _ = ∑ s ∈ K, ∑ u : Finset ι, fourierCoeff p s *
          (if u ⊆ s then (-2 : ℝ)^u.card * (B u : ℝ) else 0) := by
      simp only [parityChartProj, hc, Finset.mul_sum]
    _ = ∑ u : Finset ι, ∑ s ∈ K, fourierCoeff p s *
          (if u ⊆ s then (-2 : ℝ)^u.card * (B u : ℝ) else 0) := Finset.sum_comm
    _ = ∑ u : Finset ι, (z u : ℝ) * (B u : ℝ) := by
      apply Finset.sum_congr rfl
      intro u _
      rw [← hz u, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro s _
      by_cases h : u ⊆ s <;> simp [h] <;> ring
    _ = _ := by push_cast; rfl

noncomputable def movedCoeff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Finset (Finset ι)) (p : Cube ι → ℝ) (r t s : Finset ι) : ℝ :=
  (if mask r s ∈ K then fourierCoeff p (mask r s) else 0) +
  (if mask t s ∈ K then 0 else fourierCoeff p (mask t s))

private theorem shift_coeff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c s : Finset ι) (g : Cube ι → ℝ) :
    fourierCoeff (fun x => character c x * g x) s = fourierCoeff g (mask c s) := by
  simp only [coeffAvg (inferInstance : Fintype (Cube ι))]
  apply congrArg average
  funext x
  rw [← char_mul]
  ring

private theorem sub_coeff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f g : Cube ι → ℝ) (s : Finset ι) :
    fourierCoeff (fun x => f x - g x) s = fourierCoeff f s - fourierCoeff g s := by
  simp only [coeffAvg (inferInstance : Fintype (Cube ι)), average, sub_mul,
    Finset.sum_sub_distrib, mul_sub]

private theorem finish_seed {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Finset (Finset ι)) (p : Cube ι → ℝ) (hp : IsBoolean p)
    (r t : Finset ι) (d : ℕ)
    (piece : ∀ x, character r x ≠ character t x →
      parityChartProj K p x = 0 ∨ parityChartProj K p x = p x)
    (cap : ∀ s : Finset ι, d < s.card → movedCoeff K p r t s = 0)
    (gain : Real.sqrt (d : ℝ) < ∑ i : ι, movedCoeff K p r t {i}) :
    ∃ F : Cube ι → ℝ, IsBoolean F ∧
      Real.sqrt (fourierDegree F : ℝ) < singletonSum F := by
  let a := parityChartProj K p
  let F (x : Cube ι) := character r x * a x + character t x * (p x - a x)
  have unit (c : Finset ι) (x : Cube ι) :
      character c x * p x = -1 ∨ character c x * p x = 1 := by
    have h := cut_char_self c x
    have hz : (character c x * p x + 1) * (character c x * p x - 1) = 0 := by
      rcases hp x with e | e <;> rw [e] <;> nlinarith only [h]
    rcases mul_eq_zero.mp hz with h | h
    · left; linarith only [h]
    · right; linarith only [h]
  have hF : IsBoolean F := by
    intro x
    by_cases hx : character r x = character t x
    · have he : F x = character t x * p x := by dsimp only [F]; rw [hx]; ring
      rw [he]
      exact unit t x
    · have h : a x = 0 ∨ a x = p x := piece x hx
      rcases h with e | e
      · simpa [F, e] using unit t x
      · simpa [F, e] using unit r x
  have addC (f g : Cube ι → ℝ) (s : Finset ι) :
      fourierCoeff (fun x => f x + g x) s = fourierCoeff f s + fourierCoeff g s := by
    simp only [coeffAvg (inferInstance : Fintype (Cube ι)), average, add_mul,
      Finset.sum_add_distrib, mul_add]
  have law (s : Finset ι) : fourierCoeff F s = movedCoeff K p r t s := by
    dsimp only [F]
    rw [addC (fun x => character r x * a x) (fun x => character t x * (p x - a x)),
      shift_coeff r s a, shift_coeff t s (fun x => p x - a x), sub_coeff]
    simp only [a, parityChart_proj_coeff, movedCoeff]
    by_cases h : mask t s ∈ K <;> simp [h]
  have hd : fourierDegree F ≤ d :=
    (degree_test F d).2 (fun s hs => (law s).trans (cap s hs))
  have hdR : (fourierDegree F : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  refine ⟨F, hF, (Real.sqrt_le_sqrt hdR).trans_lt ?_⟩
  simpa only [singletonSum, law] using gain

theorem two_center_seed {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Finset (Finset ι)) (p : Cube ι → ℝ) (hp : IsBoolean p)
    (r t : Finset ι) (d : ℕ)
    (grid : ∀ u : Finset ι, ∃ z : ℤ, (-2 : ℝ)^u.card *
      (∑ s ∈ K, if u ⊆ s then fourierCoeff p s else 0) = (z : ℝ))
    (cap : ∀ s : Finset ι, d < s.card → movedCoeff K p r t s = 0)
    (gain : Real.sqrt (d : ℝ) < ∑ i : ι, movedCoeff K p r t {i}) :
    ∃ F : Cube ι → ℝ, IsBoolean F ∧
      Real.sqrt (fourierDegree F : ℝ) < singletonSum F := by
  apply finish_seed K p hp r t d _ cap gain
  intro x _
  have h := ((parityChart_boolean_iff_integral K p hp).2
    (projection_integral K p grid)) x
  change 2 * parityChartProj K p x - p x = -1 ∨
    2 * parityChartProj K p x - p x = 1 at h
  rcases hp x with hx | hx <;> rcases h with h | h <;>
    first | (left; linarith only [hx, h]) | (right; linarith only [hx, h])

/-- Only the slice where the centers disagree needs a box constraint. The
collision sum vanishes identically if translation by `r △ t` preserves `K`;
in that case, for fixed centers and `K`, all the search constraints on the
Boolean truth table `p` are linear. -/
theorem two_center_half_box_seed {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Finset (Finset ι)) (p : Cube ι → ℝ) (hp : IsBoolean p)
    (r t : Finset ι) (d : ℕ)
    (box : ∀ x, character r x ≠ character t x → |2 * parityChartProj K p x - p x| ≤ 1)
    (collision : 0 ≤ ∑ s ∈ K, fourierCoeff p s *
      (if mask (mask r t) s ∈ K then 0 else fourierCoeff p (mask (mask r t) s)))
    (cap : ∀ s : Finset ι, d < s.card → movedCoeff K p r t s = 0)
    (gain : Real.sqrt (d : ℝ) < ∑ i : ι, movedCoeff K p r t {i}) :
    ∃ F : Cube ι → ℝ, IsBoolean F ∧
      Real.sqrt (fourierDegree F : ℝ) < singletonSum F := by
  let a := parityChartProj K p
  let b (x : Cube ι) := p x - a x
  let v := mask r t
  have cb (s : Finset ι) : fourierCoeff b s =
      if s ∈ K then 0 else fourierCoeff p s := by
    change fourierCoeff (fun x => p x - parityChartProj K p x) s = _
    rw [sub_coeff, parityChart_proj_coeff]
    by_cases h : s ∈ K <;> simp [h]
  have inner (g : Cube ι → ℝ) : average (fun x => a x * g x) =
      ∑ s ∈ K, fourierCoeff p s * fourierCoeff g s := parityChart_inner K p g
  have orth : average (fun x => a x * b x) = 0 := by
    rw [inner]
    exact Finset.sum_eq_zero fun s hs => by simp [cb, hs]
  have corr : 0 ≤ average (fun x => a x * (character v x * b x)) := by
    rw [inner (fun x => character v x * b x)]
    simp only [shift_coeff, cb]
    exact collision
  let G (x : Cube ι) := a x * b x - a x * (character v x * b x)
  have avg_le : average G ≤ 0 := by
    have he : average G = average (fun x => a x * b x) -
        average (fun x => a x * (character v x * b x)) := by
      simp only [G, average, Finset.sum_sub_distrib, mul_sub]
    rw [he, orth, zero_sub]
    exact neg_nonpos.mpr corr
  have off (x : Cube ι) (hx : character r x ≠ character t x) :
      character v x = -1 := by
    have he : (character r x - character t x) * (character r x + character t x) = 0 := by
      nlinarith only [cut_char_self r x, cut_char_self t x]
    have hn := (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hx)
    have hneg : character r x = -character t x := by linarith only [hn]
    change character (mask r t) x = _
    rw [← char_mul, hneg, neg_mul, cut_char_self]
  have goff (x : Cube ι) (hx : character r x ≠ character t x) :
      G x = 2 * (a x * b x) := by
    dsimp only [G]
    rw [off x hx]
    ring
  have nonneg (x : Cube ι) : 0 ≤ G x := by
    by_cases hx : character r x = character t x
    · have hv : character v x = 1 := by
        change character (mask r t) x = 1
        rw [← char_mul, hx, cut_char_self]
      simp [G, hv]
    · rw [goff x hx]
      apply mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
      have hh : |2 * a x - p x| ≤ 1 := box x hx
      obtain ⟨hl,hu⟩ := abs_le.mp hh
      dsimp only [b]
      rcases hp x with he | he
      · rw [he] at hl hu ⊢
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      · rw [he] at hl hu ⊢
        exact mul_nonneg (by linarith) (by linarith)
  have sum_le : (∑ x, G x) ≤ 0 := by
    by_contra! h
    have hc : 0 < (Fintype.card (Cube ι) : ℝ)⁻¹ := by positivity
    exact (not_lt_of_ge avg_le) (mul_pos hc h)
  have total : (∑ x, G x) = 0 :=
    le_antisymm sum_le (Finset.sum_nonneg fun x _ => nonneg x)
  apply finish_seed K p hp r t d _ cap gain
  intro x hx
  have he := (Finset.sum_eq_zero_iff_of_nonneg
    (fun y (_ : y ∈ (Finset.univ : Finset (Cube ι))) => nonneg y)).mp total
    x (Finset.mem_univ x)
  rw [goff x hx] at he
  have hprod : a x * b x = 0 := by linarith only [he]
  rcases mul_eq_zero.mp hprod with h | h
  · exact Or.inl h
  · have h' : p x - a x = 0 := h
    exact Or.inr (sub_eq_zero.mp h').symm

end ParitySplice
```
