```lean
namespace FoldWalsh

theorem kernel {ι : Type*} [Fintype ι] (x y : Cube ι) :
    ∑ s : Finset ι, character s x * character s y =
      if x = y then (2 : ℝ)^Fintype.card ι else 0 := by
  classical
  have H := Finset.prod_one_add (f := fun i => sign (x i) * sign (y i)) (Finset.univ : Finset ι)
  simp only [Finset.powerset_univ, Finset.prod_mul_distrib] at H
  unfold character
  rw [← H]
  have h (i : ι) : 1 + sign (x i) * sign (y i) = if x i = y i then (2 : ℝ) else 0 := by
    cases hx : x i <;> cases hy : y i <;> norm_num [sign]
  simp_rw [h]
  rw [Finset.prod_ite_zero]
  by_cases he : x = y
  · subst y
    simp
  · have hn : ¬ (∀ i ∈ (Finset.univ : Finset ι), x i = y i) :=
      fun H => he (funext fun i => H i (Finset.mem_univ _))
    rw [if_neg hn, if_neg he]

theorem inversion {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) (x : Cube ι) :
    ∑ s : Finset ι, fourierCoeff f s * character s x = f x := by
  classical
  unfold fourierCoeff average
  calc
    _ = (Fintype.card (Cube ι) : ℝ)⁻¹ *
        ∑ y, f y * ∑ s : Finset ι, character s y * character s x := by
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro s _
      ring
    _ = f x := by
      simp_rw [kernel, mul_ite, mul_zero]
      rw [Finset.sum_ite_eq']
      simp [Cube, Fintype.card_pi, mul_left_comm]

def point {ι : Type*} [DecidableEq ι] (t : Finset ι) : Cube ι := fun i => decide (i ∈ t)

noncomputable def diff {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : Cube ι → ℝ) : ℝ :=
  ∑ t ∈ s.powerset, (-1 : ℝ)^t.card * f (point t)

theorem char_point {ι : Type*} [DecidableEq ι] (z t : Finset ι) :
    character z (point t) = ∏ i ∈ t, if i ∈ z then (-1 : ℝ) else 1 := by
  simp [character, point, sign, Finset.prod_ite_mem, Finset.inter_comm]

theorem diff_char {ι : Type*} [DecidableEq ι] (s z : Finset ι) :
    diff s (character z) = if s ⊆ z then (2 : ℝ)^s.card else 0 := by
  calc
    _ = ∑ t ∈ s.powerset, ∏ i ∈ t, (if i ∈ z then 1 else -1 : ℝ) := by
      unfold diff
      apply Finset.sum_congr rfl
      intro t _
      rw [char_point, ← Finset.prod_const (s := t) (-1 : ℝ), ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i ∈ z <;> norm_num [hi]
    _ = ∏ i ∈ s, (1 + (if i ∈ z then 1 else -1 : ℝ)) := (Finset.prod_one_add s).symm
    _ = ∏ i ∈ s, if i ∈ z then (2 : ℝ) else 0 := by
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i ∈ z <;> norm_num [hi]
    _ = _ := by
      rw [Finset.prod_ite_zero, Finset.prod_const]
      rfl

theorem diff_spectral {ι : Type*} [Fintype ι] [DecidableEq ι] (s : Finset ι) (f : Cube ι → ℝ) :
    diff s f = 2^s.card * ∑ z : Finset ι with s ⊆ z, fourierCoeff f z := by
  calc
    _ = ∑ t ∈ s.powerset, (-1 : ℝ)^t.card *
        ∑ z : Finset ι, fourierCoeff f z * character z (point t) := by simp_rw [inversion]; rfl
    _ = ∑ z : Finset ι, fourierCoeff f z * diff s (character z) := by
      simp_rw [diff, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro z _
      apply Finset.sum_congr rfl
      intro t _
      ring
    _ = _ := by
      simp_rw [diff_char, Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero]
      apply Finset.sum_congr rfl
      intro z _
      by_cases h : s ⊆ z <;> simp [h, mul_comm]

theorem diff_even {ι : Type*} [DecidableEq ι] (s : Finset ι) (hs : s.Nonempty)
    (f : Cube ι → ℝ) (hf : IsBoolean f) : ∃ z : ℤ, diff s f = 2*(z : ℝ) := by
  classical
  let q (t : Finset ι) : ℤ := if f (point t) = -1 then -1 else 0
  have hq (t : Finset ι) : f (point t) = 2*(q t : ℝ)+1 := by
    rcases hf (point t) with hh | hh <;> norm_num [q, hh]
  have hz : ∑ t ∈ s.powerset, (-1 : ℝ)^t.card = 0 := by
    simpa [diff, character, hs.ne_empty] using diff_char s (∅ : Finset ι)
  refine ⟨∑ t ∈ s.powerset, (-1 : ℤ)^t.card * q t, ?_⟩
  unfold diff
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  rw [Finset.mul_sum]
  calc
    _ = ∑ t ∈ s.powerset, (2*((-1 : ℝ)^t.card*(q t : ℝ)) + (-1 : ℝ)^t.card) := by
      apply Finset.sum_congr rfl
      intro t _
      rw [hq]
      ring
    _ = _ := by rw [Finset.sum_add_distrib, hz, add_zero]

theorem scaled_super {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ℕ)
    (s : Finset ι) (hs : s.Nonempty) (hd : s.card ≤ d+1)
    (f : Cube ι → ℝ) (hf : IsBoolean f) :
    ∃ q : ℤ, (2 : ℝ)^d * (∑ z : Finset ι with s ⊆ z, fourierCoeff f z) =
      2^(d+1-s.card) * (q : ℝ) := by
  obtain ⟨q, hq⟩ := diff_even s hs f hf
  rw [diff_spectral] at hq
  have hpos := hs.card_pos
  have hcard : s.card = (s.card-1)+1 := by omega
  rw [hcard, pow_succ] at hq
  have hhalf : (2 : ℝ)^(s.card-1) * (∑ z : Finset ι with s ⊆ z, fourierCoeff f z) = q := by
    linarith only [hq]
  have hsplit : d+1-s.card + (s.card-1) = d := by omega
  exact ⟨q, by rw [← hhalf, ← mul_assoc, ← pow_add, hsplit]⟩

theorem granularity {ι : Type*} [Fintype ι] (d : ℕ) (f : Cube ι → ℝ)
    (hf : IsBoolean f) (hd : fourierDegree f ≤ d+1) (s : Finset ι) :
    ∃ q : ℤ, (2 : ℝ)^d * fourierCoeff f s = (q : ℝ) := by
  classical
  suffices H : ∀ k : ℕ, ∀ t : Finset ι, Fintype.card ι - t.card = k →
      ∃ q : ℤ, (2 : ℝ)^d * fourierCoeff f t = (q : ℝ) from H _ s rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro t ht
    by_cases hbig : d+1 < t.card
    · have hz : fourierCoeff f t = 0 := by
        by_contra hn
        have hm : t ∈ (Finset.univ.filter fun z : Finset ι => fourierCoeff f z ≠ 0) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩
        have hh : t.card ≤ fourierDegree f := Finset.le_sup (f := Finset.card) hm
        omega
      exact ⟨0, by simp [hz]⟩
    let A := (Finset.univ : Finset (Finset ι)).filter (t ⊆ ·)
    have htA : t ∈ A := by simp [A]
    have hall : ∃ q : ℤ, (2 : ℝ)^d * A.sum (fourierCoeff f) = (q : ℝ) := by
      change ∃ q : ℤ, (2 : ℝ)^d * (∑ z : Finset ι with t ⊆ z, fourierCoeff f z) = (q : ℝ)
      rcases t.eq_empty_or_nonempty with h0 | hne
      · subst t
        have HH : ∑ z : Finset ι, fourierCoeff f z = f (fun _ => false) := by
          simpa [character, sign] using inversion f (fun _ => false)
        rcases hf (fun _ => false) with hx | hx
        · exact ⟨-(2:ℤ)^d, by simp [HH, hx]⟩
        · exact ⟨(2:ℤ)^d, by simp [HH, hx]⟩
      · obtain ⟨q,hq⟩ := scaled_super d t hne (by omega) f hf
        exact ⟨(2:ℤ)^(d+1-t.card)*q, by simpa using hq⟩
    obtain ⟨q, hq⟩ := hall
    rw [Finset.mul_sum] at hq
    let G (z : Finset ι) := (2 : ℝ)^d * fourierCoeff f z
    have hz (z : Finset ι) (hm : z ∈ A.erase t) : G z = (⌊G z⌋ : ℝ) := by
      obtain ⟨hne, hzA⟩ := Finset.mem_erase.mp hm
      have hsub : t ⊆ z := (Finset.mem_filter.mp hzA).2
      have hcard := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, Ne.symm hne⟩)
      have hbound := Finset.card_le_univ z
      obtain ⟨v,hv⟩ := ih (Fintype.card ι - z.card) (by omega) z rfl
      change G z = (v : ℝ) at hv
      rw [hv, Int.floor_intCast]
    have he := Finset.sum_congr (s₁ := A.erase t) rfl hz
    have hsum := Finset.sum_erase_add A G htA
    change A.sum G = (q : ℝ) at hq
    rw [he, hq] at hsum
    refine ⟨q - ∑ z ∈ A.erase t, ⌊G z⌋, ?_⟩
    rw [Int.cast_sub, Int.cast_sum]
    change G t = _
    linarith only [hsum]

theorem super_divides {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ℕ) (s : Finset ι) (hs : s.Nonempty) (hd : s.card ≤ d+1)
    (f : Cube ι → ℝ) (hf : IsBoolean f) (g : Finset ι → ℤ)
    (hg : ∀ z, (g z : ℝ) = 2^d * fourierCoeff f z) :
    (2 : ℤ)^(d+1-s.card) ∣ ∑ z : Finset ι with s ⊆ z, g z := by
  obtain ⟨q,hq⟩ := scaled_super d s hs hd f hf
  refine ⟨q, ?_⟩
  have hh : (∑ z : Finset ι with s ⊆ z, (g z : ℝ)) = 2^(d+1-s.card)*(q : ℝ) := by
    simp_rw [hg]
    rw [← Finset.mul_sum]
    exact hq
  exact_mod_cast hh

theorem quintic_integer_spectrum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Cube ι → ℝ) (hf : IsBoolean f) (hd : fourierDegree f ≤ 5) :
    ∃ g : Finset ι → ℤ, (∀ s, (g s : ℝ) = 16 * fourierCoeff f s) ∧
      ∀ s : Finset ι, s.Nonempty → s.card ≤ 5 →
        (2 : ℤ)^(5-s.card) ∣ ∑ z : Finset ι with s ⊆ z, g z := by
  choose g hg using granularity 4 f hf hd
  refine ⟨g, fun s => ?_, fun s hs hcard => super_divides 4 s hs hcard f hf g (fun z => (hg z).symm)⟩
  norm_num only [show (2 : ℝ)^4 = 16 by norm_num] at hg
  exact (hg s).symm

end FoldWalsh

#check Equiv.sum_comp
#check Finset.card_sdiff_of_subset
#check Finset.dvd_sum
#check Finset.insert_subset_iff
#check Even.neg_one_pow
#check Finset.prod_neg
#check Finset.sum_ite_mem
#check Finset.card_insert_of_notMem
```
