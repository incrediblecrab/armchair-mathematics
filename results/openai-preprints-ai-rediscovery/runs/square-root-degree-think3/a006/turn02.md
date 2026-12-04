```lean
namespace FractionalPalette

noncomputable section

variable {ι κ : Type*}

def score (r : κ → ℝ) (t : Finset κ) (y : Cube κ) : ℝ :=
  ∑ j ∈ t, r j * sign (y j)

def walk [Fintype κ] [DecidableEq κ] (r : κ → ℝ) (t : Finset κ) : ℝ :=
  average (fun y => |score r t y|)

def HasOddCut (B : ι → Finset κ) (s : Finset ι) (j : κ) : Prop :=
  ∃ (u : Finset ι) (t : Finset κ), u ⊆ s ∧ Odd u.card ∧ j ∉ t ∧
    (∀ i ∈ u, B i ⊆ t) ∧ (∀ i ∈ s, i ∉ u → Disjoint (B i) t)

private def vote (z : ℝ) : ℝ :=
  if 0 < z then 1 else if z < 0 then -1 else 0

private theorem vote_neg (z : ℝ) : vote (-z) = -vote z := by
  unfold vote
  split_ifs <;> linarith

private theorem vote_abs (z : ℝ) : |vote z| ≤ 1 := by
  unfold vote
  split_ifs <;> norm_num

private theorem vote_mul (z : ℝ) : vote z * z = |z| := by
  rcases lt_trichotomy z 0 with h | h | h
  · simp [vote, h, not_lt.mpr h.le, abs_of_neg h]
  · subst z
    norm_num [vote]
  · simp [vote, h, abs_of_pos h]

private theorem avMono {α : Type*} [Fintype α] {g h : α → ℝ}
    (H : ∀ x, g x ≤ h x) : average g ≤ average h := by
  unfold average
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => H x) (by positivity)

private theorem avMix {α β : Type*} [Fintype α] [Fintype β]
    (w : β → ℝ) (g : β → α → ℝ) :
    average (fun x => ∑ i, w i * g i x) = ∑ i, w i * average (g i) := by
  classical
  unfold average
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.mul_sum]
  ring

private theorem extension_bound [Fintype ι] (f : Cube ι → ℝ) (hf : IsBoolean f)
    (b : ι → ℝ) (hb : ∀ i, |b i| ≤ 1) :
    |∑ s : Finset ι, fourierCoeff f s * ∏ i ∈ s, b i| ≤ 1 := by
  classical
  have ex (x : Cube ι) : CylinderCharge.density b x =
      ∑ s : Finset ι, (∏ i ∈ s, b i) * character s x := by
    unfold CylinderCharge.density
    rw [Finset.prod_one_add]
    simp [character, Finset.prod_mul_distrib]
  have point (x : Cube ι) : f x * CylinderCharge.density b x =
      ∑ s : Finset ι, (∏ i ∈ s, b i) * (f x * character s x) := by
    rw [ex, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    ring
  have eqv : average (fun x => f x * CylinderCharge.density b x) =
      ∑ s : Finset ι, fourierCoeff f s * ∏ i ∈ s, b i := by
    calc
      _ = average (fun x => ∑ s : Finset ι,
            (∏ i ∈ s, b i) * (f x * character s x)) := congrArg average (funext point)
      _ = ∑ s : Finset ι, (∏ i ∈ s, b i) * average (fun x => f x * character s x) :=
        avMix _ _
      _ = _ := Finset.sum_congr rfl fun s _ => mul_comm _ _
  have hn (x : Cube ι) : 0 ≤ CylinderCharge.density b x := by
    apply Finset.prod_nonneg
    intro i _
    obtain ⟨hl, hu⟩ := abs_le.mp (hb i)
    cases e : x i <;> simp [sign, e] <;> linarith
  have mass : average (CylinderCharge.density b) = 1 := by
    simpa [character] using CylinderCharge.density_character b (∅ : Finset ι)
  have both (x : Cube ι) :
      -CylinderCharge.density b x ≤ f x * CylinderCharge.density b x ∧
      f x * CylinderCharge.density b x ≤ CylinderCharge.density b x := by
    rcases hf x with h | h <;> rw [h] <;> constructor <;> linarith only [hn x]
  have negav : average (fun x => -CylinderCharge.density b x) =
      -average (CylinderCharge.density b) := by simp [average]
  rw [← eqv, abs_le]
  constructor
  · have h := avMono fun x => (both x).1
    rwa [negav, mass] at h
  · exact (avMono fun x => (both x).2).trans mass.le

private def flip [DecidableEq κ] (t : Finset κ) : Cube κ ≃ Cube κ where
  toFun y j := if j ∈ t then !(y j) else y j
  invFun y j := if j ∈ t then !(y j) else y j
  left_inv y := by funext j; by_cases h : j ∈ t <;> simp [h]
  right_inv y := by funext j; by_cases h : j ∈ t <;> simp [h]

private theorem flip_bit [DecidableEq κ] (t : Finset κ) (y : Cube κ) (j : κ) :
    sign (flip t y j) = if j ∈ t then -sign (y j) else sign (y j) := by
  by_cases h : j ∈ t <;> cases e : y j <;> simp [flip, sign, h, e]

private theorem score_in [DecidableEq κ] (r : κ → ℝ) {a t : Finset κ}
    (h : a ⊆ t) (y : Cube κ) : score r a (flip t y) = -score r a y := by
  unfold score
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  rw [flip_bit, if_pos (h hj), mul_neg]

private theorem score_out [DecidableEq κ] (r : κ → ℝ) {a t : Finset κ}
    (h : Disjoint a t) (y : Cube κ) : score r a (flip t y) = score r a y := by
  unfold score
  apply Finset.sum_congr rfl
  intro j hj
  rw [flip_bit, if_neg (Finset.disjoint_left.mp h hj)]

private theorem cancel [Fintype κ] [DecidableEq κ] (t : Finset κ) (g : Cube κ → ℝ)
    (h : ∀ y, g (flip t y) = -g y) : average g = 0 := by
  have H := (flip t).sum_comp g
  simp only [h, Finset.sum_neg_distrib] at H
  have hz : (∑ y, g y) = 0 := by linarith only [H]
  simp [average, hz]

private theorem moment [Fintype κ] [DecidableEq κ]
    (r : κ → ℝ) (t : Finset κ) (g : Cube κ → ℝ) :
    average (fun y => g y * score r t y) =
      ∑ j ∈ t, average (fun y => g y * (r j * sign (y j))) := by
  classical
  have point (y : Cube κ) : g y * score r t y =
      ∑ j ∈ t, g y * (r j * sign (y j)) := by rw [score, Finset.mul_sum]
  simp only [point, average]
  rw [Finset.sum_comm, Finset.mul_sum]

private theorem own_moment [Fintype κ] [DecidableEq κ] (r : κ → ℝ) (t : Finset κ) :
    average (fun y => vote (score r t y) * score r Finset.univ y) = walk r t := by
  classical
  calc
    _ = ∑ j, average (fun y => vote (score r t y) * (r j * sign (y j))) :=
      moment _ _ _
    _ = ∑ j ∈ t, average (fun y => vote (score r t y) * (r j * sign (y j))) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ t)
      intro j _ hj
      have hd : Disjoint t ({j} : Finset κ) := by
        apply Finset.disjoint_left.mpr
        intro k hk hm
        exact hj ((Finset.mem_singleton.mp hm) ▸ hk)
      apply cancel {j}
      intro y
      rw [score_out r hd, flip_bit, if_pos (Finset.mem_singleton_self j)]
      ring
    _ = average (fun y => vote (score r t y) * score r t y) := (moment _ _ _).symm
    _ = _ := by simp only [walk, vote_mul]

private def votes (r : κ → ℝ) (B : ι → Finset κ) (s : Finset ι) (y : Cube κ) : ℝ :=
  ∏ i ∈ s, vote (score r (B i) y)

private theorem flip_votes [DecidableEq κ] (r : κ → ℝ) (B : ι → Finset κ)
    {s u : Finset ι} {t : Finset κ} (hu : u ⊆ s)
    (hin : ∀ i ∈ u, B i ⊆ t) (hout : ∀ i ∈ s, i ∉ u → Disjoint (B i) t)
    (y : Cube κ) :
    votes r B s (flip t y) = (-1 : ℝ)^u.card * votes r B s y := by
  classical
  let m (i : ι) : ℝ := if i ∈ u then -1 else 1
  have hm : (∏ i ∈ s, m i) = (-1 : ℝ)^u.card := by
    calc
      _ = ∏ i ∈ u, m i := (Finset.prod_subset hu (by
        intro i _ hi
        simp [m, hi])).symm
      _ = ∏ _i ∈ u, (-1 : ℝ) := Finset.prod_congr rfl fun i hi => by simp [m, hi]
      _ = _ := by simp
  calc
    _ = ∏ i ∈ s, (m i * vote (score r (B i) y)) := by
      apply Finset.prod_congr rfl
      intro i hi
      by_cases h : i ∈ u
      · rw [score_in r (hin i h), vote_neg]
        simp [m, h]
      · rw [score_out r (hout i hi h)]
        simp [m, h]
    _ = _ := by simp only [Finset.prod_mul_distrib, hm, votes]

private theorem other_moment [Fintype κ] [DecidableEq κ]
    (r : κ → ℝ) (B : ι → Finset κ)
    (s : Finset ι) (hs : s.card ≠ 1)
    (cuts : 1 < s.card → Odd s.card → ∀ j, HasOddCut B s j) :
    average (fun y => votes r B s y * score r Finset.univ y) = 0 := by
  classical
  rw [moment]
  apply Finset.sum_eq_zero
  intro j _
  by_cases he : s.card % 2 = 0
  · apply cancel (Finset.univ : Finset κ)
    intro y
    have H := flip_votes r B (s := s) (u := s) (t := Finset.univ) (by rfl)
      (fun i _ => Finset.subset_univ _) (fun i hi hn => (hn hi).elim) y
    have hcard : s.card = 2 * (s.card / 2) := by omega
    have hp : (-1 : ℝ)^s.card = 1 := by rw [hcard, pow_mul] <;> norm_num
    rw [H, hp, one_mul, flip_bit, if_pos (Finset.mem_univ j)]
    ring
  · have ho : Odd s.card := ⟨s.card / 2, by omega⟩
    obtain ⟨u, t, hu, ⟨k, hk⟩, hj, hin, hout⟩ := cuts (by omega) ho j
    apply cancel t
    intro y
    have H := flip_votes r B hu hin hout y
    have hcard : u.card = 2*k + 1 := by omega
    have hp : (-1 : ℝ)^u.card = -1 := by rw [hcard, pow_succ, pow_mul] <;> norm_num
    rw [H, hp, flip_bit, if_neg hj]
    ring

theorem fractional_palette_bound [Fintype ι] [Fintype κ] [DecidableEq κ]
    (f : Cube ι → ℝ) (hf : IsBoolean f) (B : ι → Finset κ) (r : κ → ℝ)
    (cuts : ∀ s, fourierCoeff f s ≠ 0 → 1 < s.card → Odd s.card →
      ∀ j, HasOddCut B s j) :
    (∑ i, |fourierCoeff f {i}| * walk r (B i)) ≤ walk r Finset.univ := by
  classical
  let a : Finset ι → ℝ := fourierCoeff f
  let o (i : ι) := vote (a {i})
  let c (s : Finset ι) := a s * ∏ i ∈ s, o i
  have singleton (i : ι) : c {i} = |a {i}| := by
    simp only [c, o, Finset.prod_singleton]
    rw [mul_comm, vote_mul]
  have bounded (y : Cube κ) : |∑ s, c s * votes r B s y| ≤ 1 := by
    let b (i : ι) := o i * vote (score r (B i) y)
    have hb (i : ι) : |b i| ≤ 1 := by
      calc
        _ = |o i| * |vote (score r (B i) y)| := abs_mul _ _
        _ ≤ 1 * 1 := mul_le_mul (vote_abs _) (vote_abs _) (abs_nonneg _) zero_le_one
        _ = _ := one_mul _
    simpa only [b, c, a, votes, Finset.prod_mul_distrib, mul_assoc] using
      extension_bound f hf b hb
  have upper :
      (∑ s, c s * average (fun y => votes r B s y * score r Finset.univ y)) ≤
        walk r Finset.univ := by
    rw [← avMix]
    unfold walk
    apply avMono
    intro y
    change (∑ s, c s * (votes r B s y * score r Finset.univ y)) ≤ |score r Finset.univ y|
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul]
    calc
      _ ≤ |(∑ s, c s * votes r B s y) * score r Finset.univ y| := le_abs_self _
      _ = _ := abs_mul _ _
      _ ≤ 1 * |score r Finset.univ y| :=
        mul_le_mul_of_nonneg_right (bounded y) (abs_nonneg _)
      _ = _ := one_mul _
  have row (s : Finset ι) :
      c s * average (fun y => votes r B s y * score r Finset.univ y) =
        ∑ i, if s = {i} then |a {i}| * walk r (B i) else 0 := by
    by_cases h : ∃ i, s = {i}
    · obtain ⟨i, rfl⟩ := h
      have hm : average (fun y => votes r B {i} y * score r Finset.univ y) =
          walk r (B i) := by simpa [votes] using own_moment r (B i)
      rw [hm, singleton]
      simp
    · have hs : s.card ≠ 1 := fun h₁ => h (Finset.card_eq_one.mp h₁)
      have hz : c s * average (fun y => votes r B s y * score r Finset.univ y) = 0 := by
        by_cases ha : fourierCoeff f s = 0
        · simp [c, a, ha]
        · rw [other_moment r B s hs (cuts s ha), mul_zero]
      rw [hz]
      symm
      apply Finset.sum_eq_zero
      intro i _
      exact if_neg fun hi => h ⟨i, hi⟩
  calc
    _ = ∑ i, ∑ s : Finset ι, if s = {i} then |a {i}| * walk r (B i) else 0 := by simp [a]
    _ = ∑ s : Finset ι, ∑ i, if s = {i} then |a {i}| * walk r (B i) else 0 :=
      Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun s _ => (row s).symm
    _ ≤ _ := upper

/-- Only supported odd nonlinear masks wholly inside `A` constrain the coloring.
Their odd color fibers must not collapse to a single color. -/
theorem partial_color_bound [Fintype ι] [Fintype κ] [DecidableEq κ]
    (f : Cube ι → ℝ) (hf : IsBoolean f) (A : Finset ι) (g : ι → κ) (w : κ → ℝ)
    (avoid : ∀ s, fourierCoeff f s ≠ 0 → s ⊆ A → 1 < s.card → Odd s.card →
      ∀ j : κ, ∃ k : κ, k ≠ j ∧ Odd (s.filter (fun i => g i = k)).card) :
    (∑ i ∈ A, |fourierCoeff f {i}| * |w (g i)|) ≤ walk w Finset.univ := by
  classical
  let B (i : ι) : Finset κ := if i ∈ A then {g i} else ∅
  have H := fractional_palette_bound f hf B w (by
    intro s hs hl ho j
    by_cases h : s ⊆ A
    · obtain ⟨k, hk, hodd⟩ := avoid s hs h hl ho j
      refine ⟨s.filter (fun i => g i = k), {k}, Finset.filter_subset _ _, hodd,
        ?_, ?_, ?_⟩
      · simpa using hk.symm
      · intro i hi
        obtain ⟨his, hgi⟩ := Finset.mem_filter.mp hi
        simp [B, h his, hgi]
      · intro i hi hn
        have hgi : g i ≠ k := fun he => hn (Finset.mem_filter.mpr ⟨hi, he⟩)
        simp [B, h hi, hgi]
    · obtain ⟨i, his, hiA⟩ : ∃ i ∈ s, i ∉ A := by
        by_contra! hall
        exact h (fun v hv => hall v hv)
      refine ⟨{i}, ∅, Finset.singleton_subset_iff.mpr his, ⟨0, by simp⟩,
        by simp, ?_, by simp⟩
      intro v hv
      have he := Finset.mem_singleton.mp hv
      subst v
      simp [B, hiA])
  have one (j : κ) : walk w {j} = |w j| := by
    have value (y : Cube κ) : |score w {j} y| = |w j| := by
      simp only [score, Finset.sum_singleton, abs_mul]
      cases e : y j <;> simp [sign, e]
    have hc : (Fintype.card (Cube κ) : ℝ) ≠ 0 := by
      exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Cube κ)).ne'
    simp [walk, average, value, ← mul_assoc, hc]
  have empty : walk w ∅ = 0 := by simp [walk, score, average]
  calc
    _ = ∑ i ∈ A, |fourierCoeff f {i}| * walk w (B i) := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [B, hi, one]
    _ = ∑ i, |fourierCoeff f {i}| * walk w (B i) := by
      apply Finset.sum_subset (Finset.subset_univ A)
      intro i _ hi
      simp [B, hi, empty]
    _ ≤ _ := H

end

end FractionalPalette
```
