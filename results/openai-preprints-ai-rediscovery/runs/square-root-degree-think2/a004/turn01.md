```lean
namespace HeavyPairPacking

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem cube_kernel (x y : Cube ι) :
    (∑ s : Finset ι, character s x * character s y) =
      if x = y then (2 : ℝ) ^ Fintype.card ι else 0 := by
  classical
  have hu : (Finset.univ : Finset ι).powerset = Finset.univ := by ext; simp
  calc
    _ = ∏ i, (1 + sign (x i) * sign (y i)) := by
      rw [Finset.prod_one_add, hu]
      simp only [character, Finset.prod_mul_distrib]
    _ = _ := by
      split_ifs with h
      · subst y
        have hb (i : ι) : 1 + sign (x i) * sign (x i) = 2 := by
          cases hi : x i <;> norm_num [sign, hi]
        simp [hb]
      · obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
          by_contra! hh
          exact h (funext hh)
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        cases hx : x i <;> cases hy : y i <;> simp_all [sign]

private theorem reconstruct (f : Cube ι → ℝ) (x : Cube ι) :
    (∑ s, fourierCoeff f s * character s x) = f x := by
  classical
  have hc : (Fintype.card (Cube ι) : ℝ) = 2 ^ Fintype.card ι := by
    simp [Cube, Fintype.card_pi]
  calc
    _ = (Fintype.card (Cube ι) : ℝ)⁻¹ *
        ∑ s : Finset ι, ∑ y, f y * (character s y * character s x) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      simp only [fourierCoeff, average, mul_assoc, Finset.sum_mul]
    _ = (Fintype.card (Cube ι) : ℝ)⁻¹ *
        ∑ y, f y * (∑ s, character s y * character s x) := by
      congr 1
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = (2 ^ Fintype.card ι : ℝ)⁻¹ * (f x * 2 ^ Fintype.card ι) := by
      simp [hc, cube_kernel, mul_ite]
    _ = _ := by
      have hn : (2 : ℝ) ^ Fintype.card ι ≠ 0 := by positivity
      field_simp

private theorem energy (f : Cube ι → ℝ) :
    (∑ s, (fourierCoeff f s)^2) = average (fun x => (f x)^2) := by
  classical
  calc
    _ = (Fintype.card (Cube ι) : ℝ)⁻¹ *
        ∑ s : Finset ι, ∑ x, fourierCoeff f s * (f x * character s x) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [← Finset.mul_sum]
      unfold fourierCoeff average
      ring
    _ = _ := by
      rw [Finset.sum_comm]
      unfold average
      congr 1
      apply Finset.sum_congr rfl
      intro x _
      calc
        _ = f x * (∑ s, fourierCoeff f s * character s x) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro s _
          ring
        _ = _ := by rw [reconstruct]; ring

private def flip (i : ι) : Cube ι ≃ Cube ι where
  toFun x j := if j = i then !(x j) else x j
  invFun x j := if j = i then !(x j) else x j
  left_inv x := by funext j; by_cases h : j = i <;> simp [h]
  right_inv x := by funext j; by_cases h : j = i <;> simp [h]

private theorem flip_char (i : ι) (s : Finset ι) (x : Cube ι) :
    character s (flip i x) = (if i ∈ s then -1 else 1) * character s x := by
  have hb (j : ι) :
      sign (flip i x j) = (if j = i then (-1 : ℝ) else 1) * sign (x j) := by
    by_cases h : j = i
    · subst j
      cases hx : x i <;> norm_num [flip, sign, hx]
    · simp [flip, h]
  have hp : (∏ j ∈ s, if j = i then (-1 : ℝ) else 1) =
      if i ∈ s then -1 else 1 := by
    by_cases h : i ∈ s
    · rw [if_pos h, Finset.prod_eq_single i]
      · simp
      · intro j _ hj
        simp [hj]
      · exact fun hn => (hn h).elim
    · rw [if_neg h]
      apply Finset.prod_eq_one
      intro j hj
      exact if_neg (by rintro rfl; exact h hj)
  simp only [character, hb, Finset.prod_mul_distrib, hp]

private noncomputable def cut (i : ι) (f : Cube ι → ℝ) (x : Cube ι) : ℝ :=
  (f x - f (flip i x)) / 2

private theorem cut_coeff (i : ι) (f : Cube ι → ℝ) (s : Finset ι) :
    fourierCoeff (cut i f) s = if i ∈ s then fourierCoeff f s else 0 := by
  have hinv (x : Cube ι) : flip i (flip i x) = x := (flip i).left_inv x
  have hchange : (∑ x, f (flip i x) * character s x) =
      ∑ x, f x * character s (flip i x) := by
    simpa only [hinv] using
      (flip i).sum_comp (fun x => f x * character s (flip i x))
  have hs : (∑ x, cut i f x * character s x) =
      ((∑ x, f x * character s x) - ∑ x, f (flip i x) * character s x) / 2 := by
    calc
      _ = ∑ x, (f x * character s x - f (flip i x) * character s x) * (2:ℝ)⁻¹ := by
        apply Finset.sum_congr rfl
        intro x _
        unfold cut
        ring
      _ = _ := by rw [← Finset.sum_mul, Finset.sum_sub_distrib]; ring
  unfold fourierCoeff average
  rw [hs, hchange]
  by_cases h : i ∈ s <;> simp [flip_char, h] <;> ring

private theorem pure_ne_zero {g : Cube ι → ℝ} {t : Finset ι}
    (ht : fourierCoeff g t ≠ 0)
    (hu : ∀ u, fourierCoeff g u ≠ 0 → u = t) (x : Cube ι) : g x ≠ 0 := by
  classical
  rw [← reconstruct g x, Finset.sum_eq_single t]
  · apply mul_ne_zero ht
    unfold character
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    cases h : x i <;> norm_num [sign, h]
  · intro u _ hut
    have hz : fourierCoeff g u = 0 := by
      by_contra hn
      exact hut (hu u hn)
    simp [hz]
  · simp

private theorem paired_energy (i : ι) (v : Cube ι → ℝ)
    (h : ∀ x, (1:ℝ)/4 ≤ (v x)^2 + (v (flip i x))^2) :
    (1:ℝ)/8 ≤ average (fun x => (v x)^2) := by
  have hc : 0 < (Fintype.card (Cube ι) : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Cube ι))
  have hh : (∑ _x : Cube ι, (1:ℝ)/4) ≤
      ∑ x, ((v x)^2 + (v (flip i x))^2) := Finset.sum_le_sum fun x _ => h x
  have hs := (flip i).sum_comp (fun x => (v x)^2)
  rw [Finset.sum_add_distrib, hs] at hh
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hh
  unfold average
  rw [mul_comm, ← div_eq_mul_inv]
  apply (le_div_iff₀ hc).mpr
  linarith

-- A pair whose supported extensions have size at most three costs at least
-- 1/8 of Parseval mass. Its double difference is half-integral; if a third
-- coordinate occurs, every edge in that direction has a nonzero endpoint.
private theorem pair_energy (f : Cube ι → ℝ) (hf : IsBoolean f) (p : Finset ι)
    (hp : p.card = 2)
    (lim : ∀ t, p ⊆ t → fourierCoeff f t ≠ 0 → t.card ≤ 3)
    (hit : ∃ t, p ⊆ t ∧ fourierCoeff f t ≠ 0) :
    (1:ℝ)/8 ≤ ∑ t : Finset ι, if p ⊆ t then (fourierCoeff f t)^2 else 0 := by
  obtain ⟨i,j,_,hpij⟩ := Finset.card_eq_two.mp hp
  let v := cut i (cut j f)
  have spec (s : Finset ι) :
      fourierCoeff v s = if p ⊆ s then fourierCoeff f s else 0 := by
    by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;>
      simp [v, cut_coeff, hpij, Finset.insert_subset_iff, hi, hj]
  have grid (x : Cube ι) : v x = 0 ∨ (1:ℝ)/4 ≤ (v x)^2 := by
    rcases hf x with h₀ | h₀ <;>
      rcases hf (flip j x) with h₁ | h₁ <;>
      rcases hf (flip i x) with h₂ | h₂ <;>
      rcases hf (flip j (flip i x)) with h₃ | h₃ <;>
      norm_num [v, cut, h₀, h₁, h₂, h₃]
  have hav : (1:ℝ)/8 ≤ average (fun x => (v x)^2) := by
    by_cases he : ∃ t, p ⊆ t ∧ fourierCoeff f t ≠ 0 ∧ t ≠ p
    · obtain ⟨t,hpt,ht,htp⟩ := he
      obtain ⟨k,hkt,hkp⟩ : ∃ k ∈ t, k ∉ p := by
        by_contra! h
        exact htp (le_antisymm h hpt)
      have uniq (u : Finset ι) (hpu : p ⊆ u) (hku : k ∈ u)
          (hu : fourierCoeff f u ≠ 0) : insert k p = u := by
        apply Finset.eq_of_subset_of_card_le
        · exact Finset.insert_subset_iff.mpr ⟨hku, hpu⟩
        · simpa [hkp, hp] using lim u hpu hu
      have nz : fourierCoeff (cut k v) t ≠ 0 := by
        rwa [cut_coeff, if_pos hkt, spec, if_pos hpt]
      have one (u : Finset ι) (hu : fourierCoeff (cut k v) u ≠ 0) : u = t := by
        rw [cut_coeff] at hu
        by_cases hku : k ∈ u
        · rw [if_pos hku, spec] at hu
          by_cases hpu : p ⊆ u
          · rw [if_pos hpu] at hu
            exact (uniq u hpu hku hu).symm.trans (uniq t hpt hkt ht)
          · simp [hpu] at hu
        · simp [hku] at hu
      apply paired_energy k
      intro x
      rcases grid x with hx | hx
      · rcases grid (flip k x) with hy | hy
        · exact (pure_ne_zero nz one x (by simp [cut, hx, hy])).elim
        · nlinarith only [hy, sq_nonneg (v x)]
      · nlinarith only [hx, sq_nonneg (v (flip k x))]
    · obtain ⟨t,hpt,ht⟩ := hit
      have htp : t = p := by
        by_contra hn
        exact he ⟨t,hpt,ht,hn⟩
      subst t
      have nz : fourierCoeff v p ≠ 0 := by simpa [spec] using ht
      have one (u : Finset ι) (hu : fourierCoeff v u ≠ 0) : u = p := by
        rw [spec] at hu
        by_cases hpu : p ⊆ u
        · rw [if_pos hpu] at hu
          by_contra hn
          exact he ⟨u,hpu,hu,hn⟩
        · simp [hpu] at hu
      apply paired_energy i
      intro x
      have hx := (grid x).resolve_left (pure_ne_zero nz one x)
      nlinarith only [hx, sq_nonneg (v (flip i x))]
  calc
    _ ≤ average (fun x => (v x)^2) := hav
    _ = ∑ s, (fourierCoeff v s)^2 := (energy v).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s _
      by_cases h : p ⊆ s <;> simp [spec, h]

-- For the 4-heavy/8-light search, r = 3 on H and 2 off H has squared
-- norm 68. Even a gain above sqrt(17), not just sqrt(22), forces two
-- heavy inputs never to co-occur in any supported monomial.
theorem four_heavy_missing_pair (f : Cube ι → ℝ) (hf : IsBoolean f)
    (H : Finset ι) (hH : H.card = 4)
    (cap : ∀ s, fourierCoeff f s ≠ 0 →
      9 * (s ∩ H).card + 4 * (s \ H).card ≤ 22)
    (r : ι → ℝ) (hr : (∑ i, (r i)^2) ≤ 68)
    (gain : 17 < (∑ i, fourierCoeff f {i} * r i)^2) :
    ∃ p ∈ H.powersetCard 2, ∀ s, p ⊆ s → fourierCoeff f s = 0 := by
  classical
  by_contra! hall
  let T := H.powersetCard 2
  let a (s : Finset ι) := (fourierCoeff f s)^2
  have shape (s : Finset ι) (hn : fourierCoeff f s ≠ 0) :
      (s ∩ H).card ≤ 2 ∧ (2 ≤ (s ∩ H).card → s.card ≤ 3) := by
    have hsub : s ∩ H ⊆ s := fun _ h => (Finset.mem_inter.mp h).1
    have he : s \ H = s \ (s ∩ H) := by
      ext i
      simp only [Finset.mem_sdiff, Finset.mem_inter]
      tauto
    have hd : (s \ H).card = s.card - (s ∩ H).card := by
      rw [he, Finset.card_sdiff hsub]
    have hc := cap s hn
    have hle := Finset.card_le_card hsub
    omega
  have sub (p s : Finset ι) (hp : p ∈ T) (hps : p ⊆ s) : p ⊆ s ∩ H :=
    fun _ hi => Finset.mem_inter.mpr ⟨hps hi, (Finset.mem_powersetCard.mp hp).1 hi⟩
  have two (p : Finset ι) (hp : p ∈ T) : p.card = 2 :=
    (Finset.mem_powersetCard.mp hp).2
  have row (p : Finset ι) (hp : p ∈ T) :
      (1:ℝ)/8 ≤ ∑ s : Finset ι, if p ⊆ s then a s else 0 := by
    apply pair_energy f hf p (two p hp) _ (hall p hp)
    intro s hps hs
    apply (shape s hs).2
    simpa only [two p hp] using Finset.card_le_card (sub p s hp hps)
  have point (s : Finset ι) :
      (if s.card = 1 then a s else 0) +
        (∑ p ∈ T, if p ⊆ s then a s else 0) ≤ a s := by
    by_cases hz : fourierCoeff f s = 0
    · simp [a, hz]
    by_cases he : ∃ p ∈ T, p ⊆ s
    · obtain ⟨p,hp,hps⟩ := he
      have unique (q : Finset ι) (hq : q ∈ T) (hqs : q ⊆ s) : q = s ∩ H :=
        Finset.eq_of_subset_of_card_le (sub q s hq hqs)
          (by simpa only [two q hq] using (shape s hz).1)
      have hs1 : s.card ≠ 1 := by
        have hle := Finset.card_le_card hps
        rw [two p hp] at hle
        omega
      rw [if_neg hs1, zero_add, Finset.sum_eq_single p]
      · simp [hps]
      · intro q hq hqp
        exact if_neg (fun hqs => hqp ((unique q hq hqs).trans (unique p hp hps).symm))
      · exact fun hn => (hn hp).elim
    · have hzero : (∑ p ∈ T, if p ⊆ s then a s else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro p hp
        exact if_neg (fun hps => he ⟨p,hp,hps⟩)
      rw [hzero, add_zero]
      split_ifs
      · exact le_rfl
      · exact sq_nonneg _
  have sing : (∑ i : ι, a {i}) =
      ∑ s : Finset ι, if s.card = 1 then a s else 0 := by
    calc
      _ = ∑ i : ι, ∑ s : Finset ι, if s = {i} then a s else 0 := by simp
      _ = ∑ s : Finset ι, ∑ i : ι, if s = {i} then a s else 0 := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro s _
        by_cases h : s.card = 1
        · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp h
          simp
        · have hi (i : ι) : s ≠ {i} := by rintro rfl; simp at h
          simp [hi,h]
  have total : (∑ s, a s) = 1 := by
    have hsq (x : Cube ι) : (f x)^2 = 1 := by
      rcases hf x with h | h <;> norm_num [h]
    have hc : (Fintype.card (Cube ι) : ℝ) ≠ 0 := by
      exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Cube ι)).ne'
    change (∑ s, (fourierCoeff f s)^2) = 1
    rw [energy]
    simp [average, hsq, hc]
  have hcard : T.card = 6 := by
    norm_num [T, Finset.card_powersetCard, hH, Nat.choose]
  have lb := Finset.sum_le_sum row
  simp only [Finset.sum_const, nsmul_eq_mul, hcard] at lb
  have swap : (∑ p ∈ T, ∑ s : Finset ι, if p ⊆ s then a s else 0) =
      ∑ s : Finset ι, ∑ p ∈ T, if p ⊆ s then a s else 0 := Finset.sum_comm
  rw [swap] at lb
  have hb := Finset.sum_le_sum (s := Finset.univ) (fun s _ => point s)
  rw [Finset.sum_add_distrib, ← sing, total] at hb
  have hlin : (∑ i : ι, a {i}) ≤ 1/4 := by linarith
  let z := ∑ i, fourierCoeff f {i} * r i
  have hn : 0 ≤ ∑ i, (r i - 4*z*fourierCoeff f {i})^2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have term (i : ι) : (r i - 4*z*fourierCoeff f {i})^2 =
      (r i)^2 - (8*z)*(fourierCoeff f {i} * r i) + (16*z^2)*a {i} := by
    dsimp only [a]
    ring
  simp only [term, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hn
  change 0 ≤ (∑ i, (r i)^2) - (8*z)*z + (16*z^2)*(∑ i, a {i}) at hn
  change 17 < z^2 at gain
  nlinarith only [hn, hr, gain, mul_nonneg (sq_nonneg z) (sub_nonneg.mpr hlin)]

end HeavyPairPacking
```
