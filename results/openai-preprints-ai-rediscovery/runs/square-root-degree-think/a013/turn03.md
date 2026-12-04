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

noncomputable def gate {ι : Type*} [DecidableEq ι] (j : ι) (r : Finset ι)
    (p q : Cube ι → ℝ) (x : Cube ι) : ℝ :=
  (p x + q x + character (insert j r) x * (p x - q x)) / 2

theorem gate_boolean {ι : Type*} [DecidableEq ι] (j : ι) (r : Finset ι)
    {p q : Cube ι → ℝ} (hp : IsBoolean p) (hq : IsBoolean q) :
    IsBoolean (gate j r p q) := by
  intro x
  have hh := cut_char_self (insert j r) x
  have hz : (character (insert j r) x - 1) * (character (insert j r) x + 1) = 0 := by
    nlinarith only [hh]
  rcases mul_eq_zero.mp hz with h | h
  · have hc : character (insert j r) x = 1 := by linarith
    have he : gate j r p q x = p x := by unfold gate; rw [hc]; ring
    rw [he]
    exact hp x
  · have hc : character (insert j r) x = -1 := by linarith
    have he : gate j r p q x = q x := by unfold gate; rw [hc]; ring
    rw [he]
    exact hq x

private theorem raw_coeff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (j : ι) (r s : Finset ι) (p q : Cube ι → ℝ) :
    2 * fourierCoeff (gate j r p q) s =
      fourierCoeff p s + fourierCoeff q s +
      (fourierCoeff p (mask (insert j r) s) - fourierCoeff q (mask (insert j r) s)) := by
  let v := mask (insert j r) s
  have pt (x : Cube ι) :
      2 * (gate j r p q x * character s x) =
        p x * character s x + q x * character s x +
        (p x * character v x - q x * character v x) := by
    dsimp only [v]
    rw [← char_mul]
    unfold gate
    ring
  have hh := Finset.sum_congr (s₁ := Finset.univ) rfl (fun x _ => pt x)
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib] at hh
  simp only [coeffAvg (inferInstance : Fintype (Cube ι)), average]
  dsimp only [v] at hh
  linear_combination (Fintype.card (Cube ι) : ℝ)⁻¹ * hh

private theorem flip_back {ι : Type*} [DecidableEq ι] (j : ι) {r s : Finset ι}
    (hr : j ∉ r) (hs : j ∉ s) :
    mask (insert j r) (insert j (mask r s)) = s := by
  ext a
  by_cases h : a = j <;> by_cases ar : a ∈ r <;> by_cases as' : a ∈ s <;>
    simp_all [mask]

private theorem cancel_mask {ι : Type*} [DecidableEq ι] (r s : Finset ι) :
    mask r (mask r s) = s := by
  ext a
  by_cases ar : a ∈ r <;> by_cases as' : a ∈ s <;> simp [mask, ar, as']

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

theorem splice_search_test {ι : Type*} [Fintype ι] [DecidableEq ι]
    (j : ι) (r : Finset ι) (hr : j ∉ r) (p q : Cube ι → ℝ)
    (hp : IsBoolean p) (hq : IsBoolean q)
    (fresh : ∀ s : Finset ι, j ∈ s → fourierCoeff p s = 0 ∧ fourierCoeff q s = 0)
    (d : ℕ) :
    let F := gate j r p q
    IsBoolean F ∧
    2 * singletonSum F =
      singletonSum p + singletonSum q + (fourierCoeff p r - fourierCoeff q r) ∧
    (fourierDegree F ≤ d ↔
      ∀ s : Finset ι, j ∉ s →
        (d < s.card → fourierCoeff p s + fourierCoeff q s = 0) ∧
        (d < ((r \ s) ∪ (s \ r)).card + 1 → fourierCoeff p s = fourierCoeff q s)) := by
  let F := gate j r p q
  change IsBoolean F ∧ _ ∧ (fourierDegree F ≤ d ↔ _)
  have laws (s : Finset ι) (hs : j ∉ s) :
      2 * fourierCoeff F s = fourierCoeff p s + fourierCoeff q s ∧
      2 * fourierCoeff F (insert j (mask r s)) = fourierCoeff p s - fourierCoeff q s := by
    have hj : j ∈ mask (insert j r) s := by simp [mask, hs]
    obtain ⟨h₁,h₂⟩ := fresh _ hj
    obtain ⟨h₃,h₄⟩ := fresh _ (Finset.mem_insert_self j (mask r s))
    constructor
    · simpa only [F, h₁, h₂, sub_zero, add_zero] using raw_coeff j r s p q
    · simpa only [F, h₃, h₄, zero_add, flip_back j hr hs] using
        raw_coeff j r (insert j (mask r s)) p q
  refine ⟨gate_boolean j r hp hq, ?_, ?_⟩
  · have one (a : ι) : 2 * fourierCoeff F {a} =
        fourierCoeff p {a} + fourierCoeff q {a} +
        (if a = j then fourierCoeff p r - fourierCoeff q r else 0) := by
      by_cases ha : a = j
      · subst a
        obtain ⟨hz,hw⟩ := fresh {j} (Finset.mem_singleton_self j)
        simpa [hz, hw, mask] using (laws r hr).2
      · simpa [ha] using (laws {a} (by simp [Ne.symm ha])).1
    change 2 * singletonSum F = _
    simp only [singletonSum, Finset.mul_sum, one, Finset.sum_add_distrib]
    simp
  · rw [degree_test]
    constructor
    · intro h s hs
      obtain ⟨ha,hb⟩ := laws s hs
      have hn : j ∉ mask r s := by simp [mask, hr, hs]
      constructor
      · intro hd
        rw [h s hd, mul_zero] at ha
        exact ha.symm
      · intro hd
        have hbig : d < (insert j (mask r s)).card := by
          rwa [Finset.card_insert_of_notMem hn]
        rw [h _ hbig, mul_zero] at hb
        linarith
    · intro h t ht
      by_cases hj : j ∈ t
      · let u := t.erase j
        let s := mask r u
        have hu : j ∉ u := Finset.notMem_erase _ _
        have hs : j ∉ s := by simp [s, mask, hr, hu]
        have he : mask r s = u := cancel_mask r u
        have hh : insert j (mask r s) = t := by rw [he]; exact Finset.insert_erase hj
        have hd : d < (mask r s).card + 1 := by
          rw [he]
          exact lt_of_lt_of_eq ht (Finset.card_erase_add_one hj).symm
        have hh' := (laws s hs).2
        rw [hh, (h s hs).2 hd, sub_self] at hh'
        linarith
      · have hh := (laws t hj).1
        rw [(h t hj).1 ht] at hh
        linarith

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

theorem one_table_splice {ι : Type*} [Fintype ι] [DecidableEq ι]
    (j : ι) (r : Finset ι) (hr : j ∉ r) (p : Cube ι → ℝ) (hp : IsBoolean p)
    (fresh : ∀ s : Finset ι, j ∈ s → fourierCoeff p s = 0)
    (K : Finset (Finset ι)) (d : ℕ)
    (grid : ∀ u : Finset ι, ∃ z : ℤ, (-2 : ℝ)^u.card *
      (∑ s ∈ K, if u ⊆ s then fourierCoeff p s else 0) = (z : ℝ))
    (cap : ∀ s : Finset ι, fourierCoeff p s ≠ 0 →
      if s ∈ K then s.card ≤ d else ((r \ s) ∪ (s \ r)).card + 1 ≤ d) :
    ∃ F : Cube ι → ℝ, IsBoolean F ∧ fourierDegree F ≤ d ∧
      singletonSum F = (∑ i : ι, if {i} ∈ K then fourierCoeff p {i} else 0) +
        (if r ∈ K then 0 else fourierCoeff p r) := by
  let q := parityChartTransfer K p
  have hq : IsBoolean q :=
    (parityChart_boolean_iff_integral K p hp).2 (projection_integral K p grid)
  have law (s : Finset ι) : fourierCoeff q s =
      if s ∈ K then fourierCoeff p s else -fourierCoeff p s :=
    parityChart_transfer_coeff K p s
  have fr (s : Finset ι) (hs : j ∈ s) :
      fourierCoeff p s = 0 ∧ fourierCoeff q s = 0 := by
    exact ⟨fresh s hs, by simp [law, fresh s hs]⟩
  obtain ⟨hb, ha, hd⟩ := splice_search_test j r hr p q hp hq fr d
  refine ⟨gate j r p q, hb, hd.mpr ?_, ?_⟩
  · intro s _
    constructor
    · intro hs
      by_cases hm : s ∈ K
      · have hz : fourierCoeff p s = 0 := by
          by_contra hn
          exact (Nat.not_le_of_lt hs) (by simpa only [if_pos hm] using cap s hn)
        simp [law, hz]
      · simp [law, hm]
    · intro hs
      by_cases hm : s ∈ K
      · simp [law, hm]
      · have hz : fourierCoeff p s = 0 := by
          by_contra hn
          exact (Nat.not_le_of_lt hs) (by simpa only [if_neg hm] using cap s hn)
        simp [law, hz]
  · have hsum : singletonSum p + singletonSum q =
        2 * ∑ i : ι, if {i} ∈ K then fourierCoeff p {i} else 0 := by
      unfold singletonSum
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : ({i} : Finset ι) ∈ K <;> simp [law, h] <;> ring
    rw [hsum, law] at ha
    by_cases h : r ∈ K <;> simp only [h, if_true, if_false] at ha ⊢ <;> linarith

noncomputable def movedCoeff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Finset (Finset ι)) (p : Cube ι → ℝ) (r t s : Finset ι) : ℝ :=
  (if mask r s ∈ K then fourierCoeff p (mask r s) else 0) +
  (if mask t s ∈ K then 0 else fourierCoeff p (mask t s))

/-- The centers may use existing coordinates. Thus an entire Hamming sphere of
radius one around each center can contribute to the objective. The high-level
test is on the sum, so it admits exact cancellations between the two pieces. -/
theorem two_center_seed {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Finset (Finset ι)) (p : Cube ι → ℝ) (hp : IsBoolean p)
    (r t : Finset ι) (d : ℕ)
    (grid : ∀ u : Finset ι, ∃ z : ℤ, (-2 : ℝ)^u.card *
      (∑ s ∈ K, if u ⊆ s then fourierCoeff p s else 0) = (z : ℝ))
    (cap : ∀ s : Finset ι, d < s.card → movedCoeff K p r t s = 0)
    (gain : Real.sqrt (d : ℝ) < ∑ i : ι, movedCoeff K p r t {i}) :
    ∃ F : Cube ι → ℝ, IsBoolean F ∧
      Real.sqrt (fourierDegree F : ℝ) < singletonSum F := by
  let a := parityChartProj K p
  let F (x : Cube ι) := character r x * a x + character t x * (p x - a x)
  have hq := (parityChart_boolean_iff_integral K p hp).2 (projection_integral K p grid)
  have piece (x : Cube ι) : a x = 0 ∨ a x = p x := by
    have h := hq x
    change 2 * a x - p x = -1 ∨ 2 * a x - p x = 1 at h
    rcases hp x with hx | hx <;> rcases h with h | h <;>
      first | (left; linarith only [hx, h]) | (right; linarith only [hx, h])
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
    rcases piece x with e | e
    · simpa [F, e] using unit t x
    · simpa [F, e] using unit r x
  have shift (c s : Finset ι) (g : Cube ι → ℝ) :
      fourierCoeff (fun x => character c x * g x) s = fourierCoeff g (mask c s) := by
    simp only [coeffAvg (inferInstance : Fintype (Cube ι))]
    apply congrArg average
    funext x
    rw [← char_mul]
    ring
  have addC (f g : Cube ι → ℝ) (s : Finset ι) :
      fourierCoeff (fun x => f x + g x) s = fourierCoeff f s + fourierCoeff g s := by
    simp only [coeffAvg (inferInstance : Fintype (Cube ι)), average, add_mul,
      Finset.sum_add_distrib, mul_add]
  have subC (f g : Cube ι → ℝ) (s : Finset ι) :
      fourierCoeff (fun x => f x - g x) s = fourierCoeff f s - fourierCoeff g s := by
    simp only [coeffAvg (inferInstance : Fintype (Cube ι)), average, sub_mul,
      Finset.sum_sub_distrib, mul_sub]
  have law (s : Finset ι) : fourierCoeff F s = movedCoeff K p r t s := by
    dsimp only [F]
    rw [addC (fun x => character r x * a x) (fun x => character t x * (p x - a x)),
      shift r s a, shift t s (fun x => p x - a x), subC]
    simp only [a, parityChart_proj_coeff, movedCoeff]
    by_cases h : mask t s ∈ K <;> simp [h]
  have hd : fourierDegree F ≤ d :=
    (degree_test F d).2 (fun s hs => (law s).trans (cap s hs))
  refine ⟨F, hF, (Real.sqrt_le_sqrt (by exact_mod_cast hd)).trans_lt ?_⟩
  simpa only [singletonSum, law] using gain

end ParitySplice
```
