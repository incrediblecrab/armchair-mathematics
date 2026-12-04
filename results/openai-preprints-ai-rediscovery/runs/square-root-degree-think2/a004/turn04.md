```lean
namespace PackedFold

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem coeff_eq (f : Cube ι → ℝ) (s : Finset ι) :
    fourierCoeff f s = average (fun x => f x * character s x) := by
  unfold fourierCoeff
  exact congrArg (fun I : Fintype (Cube ι) =>
    @average (Cube ι) I (fun x => f x * character s x)) (Subsingleton.elim _ _)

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
      simp only [coeff_eq, average, mul_assoc, Finset.sum_mul]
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
      simp only [coeff_eq, average]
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
  simp only [coeff_eq, average]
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

theorem pair_energy (f : Cube ι → ℝ) (hf : IsBoolean f) (p : Finset ι)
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
    have hd : (s \ H).card = s.card - (s ∩ H).card := by
      rw [Finset.card_sdiff, Finset.inter_comm H s]
    have hle : (s ∩ H).card ≤ s.card :=
      Finset.card_le_card (fun _ h => (Finset.mem_inter.mp h).1)
    have hc := cap s hn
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

private def tog (i : ι) (s : Finset ι) : Finset ι :=
  if i ∈ s then s.erase i else insert i s

private theorem tog_char (i : ι) (s : Finset ι) (x : Cube ι) :
    character (tog i s) x = sign (x i) * character s x := by
  have ins (t : Finset ι) (ht : i ∉ t) :
      character (insert i t) x = sign (x i) * character t x := by
    simp [character, ht]
  by_cases hi : i ∈ s
  · have h := ins (s.erase i) (by simp)
    rw [Finset.insert_erase hi] at h
    rw [tog, if_pos hi, h, ← mul_assoc]
    cases e : x i <;> norm_num [sign, e]
  · simpa only [tog, if_neg hi] using ins s hi

private def diag (i j : ι) (f : Cube ι → ℝ) (x : Cube ι) : ℝ :=
  if x i = x j then f x else f (flip i x)

private theorem diag_raw (f : Cube ι → ℝ) (i j : ι) (s : Finset ι) :
    fourierCoeff (diag i j f) s =
      fourierCoeff f s - fourierCoeff (cut i f) s +
      fourierCoeff (cut i f) (tog i (tog j s)) := by
  have point (x : Cube ι) :
      diag i j f x * character s x =
        f x * character s x - cut i f x * character s x +
        cut i f x * character (tog i (tog j s)) x := by
    rw [tog_char, tog_char]
    cases hx : x i <;> cases hy : x j <;>
      simp [diag, hx, hy, sign, cut] <;> ring
  simp only [coeff_eq, average, point, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    mul_add, mul_sub]

private theorem diag_coeff (f : Cube ι → ℝ) {i j : ι} (hij : i ≠ j)
    (miss : ∀ s, i ∈ s → j ∈ s → fourierCoeff f s = 0) (s : Finset ι) :
    fourierCoeff (diag i j f) s = if i ∈ s then 0 else
      fourierCoeff f s + if j ∈ s then fourierCoeff f (insert i (s.erase j)) else 0 := by
  rw [diag_raw, cut_coeff, cut_coeff]
  by_cases hi : i ∈ s <;> by_cases hj : j ∈ s
  · simp [tog, hi, hj, hij, Finset.mem_erase]
  · simp [tog, hi, hj, hij]
  · simp [tog, hi, hj, hij, Finset.mem_erase]
  · have hz := miss (insert i (insert j s)) (by simp) (by simp)
    simp [tog, hi, hj, hij, hz]

theorem compress_missing_pair (f : Cube ι → ℝ) (hf : IsBoolean f)
    {i j : ι} (hij : i ≠ j) (miss : ∀ s, i ∈ s → j ∈ s → fourierCoeff f s = 0)
    (r c : ι → ℝ) (hr : r i = r j) (hc : c i = c j) (D : ℝ)
    (cap : ∀ s, fourierCoeff f s ≠ 0 → (∑ k ∈ s, c k) ≤ D) :
    ∃ g : Cube ι → ℝ, IsBoolean g ∧
      (∀ s, i ∈ s → fourierCoeff g s = 0) ∧
      (∀ s, fourierCoeff g s ≠ 0 → (∑ k ∈ s, c k) ≤ D) ∧
      (∑ k, fourierCoeff g {k} * r k) = ∑ k, fourierCoeff f {k} * r k := by
  refine ⟨diag i j f, ?_, ?_, ?_, ?_⟩
  · intro x
    by_cases h : x i = x j
    · simpa [diag, h] using hf x
    · simpa [diag, h] using hf (flip i x)
  · intro s hs
    simp [diag_coeff f hij miss, hs]
  · intro s hs
    by_cases hi : i ∈ s
    · exact (hs (by simp [diag_coeff f hij miss, hi])).elim
    by_cases hz : fourierCoeff f s = 0
    · by_cases hj : j ∈ s
      · have ht : fourierCoeff f (insert i (s.erase j)) ≠ 0 := by
          simpa only [diag_coeff f hij miss, if_neg hi, if_pos hj, hz, zero_add] using hs
        have hn : i ∉ s.erase j := by simp [hi]
        have he : (∑ k ∈ insert i (s.erase j), c k) = ∑ k ∈ s, c k := by
          rw [Finset.sum_insert hn, hc, add_comm, Finset.sum_erase_add s c hj]
        rw [← he]
        exact cap _ ht
      · exact (hs (by simp [diag_coeff f hij miss, hi, hj, hz])).elim
    · exact cap s hz
  · have term (k : ι) : fourierCoeff (diag i j f) {k} * r k =
        (if k = i then 0 else fourierCoeff f {k} * r k) +
        (if k = j then fourierCoeff f {i} * r i else 0) := by
      by_cases h : k = i
      · subst k
        simp [diag_coeff f hij miss, hij]
      by_cases h' : k = j
      · subst k
        simp [diag_coeff f hij miss, hij, hij.symm, hr, add_mul]
      · simp [diag_coeff f hij miss, h, Ne.symm h, h', Ne.symm h']
    calc
      _ = (∑ k : ι, if k = i then 0 else fourierCoeff f {k} * r k) +
            fourierCoeff f {i} * r i := by simp [term, Finset.sum_add_distrib]
      _ = ∑ k : ι, ((if k = i then 0 else fourierCoeff f {k} * r k) +
            if k = i then fourierCoeff f {i} * r i else 0) := by
        simp [Finset.sum_add_distrib]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro k _
        by_cases h : k = i <;> simp [h]

private noncomputable def draw : ℕ → Finset ι → (Cube ι → ℝ) → Cube ι → ℝ
  | 0, _, f, x => f x
  | k+1, B, f, x => (∑ i ∈ B, draw k (B.erase i) f (flip i x)) / B.card

private def moment : ℕ → ℕ → ℕ → ℚ
  | 0, _, _ => 1
  | k+1, n, a =>
    (((n-a : ℕ) : ℚ) * moment k (n-1) a -
      (a : ℚ) * moment k (n-1) (a-1)) / n

private theorem count_split (B s : Finset ι) (u v : ℝ) :
    (∑ i ∈ B, if i ∈ s then u else v) =
      ((B ∩ s).card : ℝ)*u + ((B.card-(B ∩ s).card : ℕ) : ℝ)*v := by
  have h₁ : B.filter (fun i => i ∈ s) = B ∩ s := by ext; simp
  have h₂ : B.filter (fun i => i ∉ s) = B \ s := by ext; simp
  calc
    _ = (∑ _i ∈ B.filter (fun i => i ∈ s), u) +
        ∑ _i ∈ B.filter (fun i => i ∉ s), v := by
      rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : i ∈ s <;> simp [h]
    _ = _ := by simp [h₁, h₂, Finset.card_sdiff, Finset.inter_comm s B]

private theorem draw_exp (c : Finset ι → ℝ) (k : ℕ) (B : Finset ι) (x : Cube ι) :
    draw k B (fun y => ∑ s, c s * character s y) x =
      ∑ s, c s * (moment k B.card (B ∩ s).card : ℝ) * character s x := by
  induction k generalizing B x with
  | zero => simp [draw, moment]
  | succ k ih =>
    simp only [draw, ih]
    rw [Finset.sum_comm, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro s _
    let a := (B ∩ s).card
    let n := B.card
    let U := c s * (moment k (n-1) (a-1) : ℝ) * (-character s x)
    let V := c s * (moment k (n-1) a : ℝ) * character s x
    have step (i : ι) (hi : i ∈ B) :
        c s * (moment k (B.erase i).card ((B.erase i) ∩ s).card : ℝ) *
          character s (flip i x) = if i ∈ s then U else V := by
      have he : B.erase i ∩ s = (B ∩ s).erase i := by
        ext j
        simp only [Finset.mem_inter, Finset.mem_erase]
        tauto
      rw [he, Finset.card_erase_of_mem hi, flip_char]
      by_cases hs : i ∈ s
      · simp [hs, Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hi,hs⟩), U, n, a]
      · have hn : i ∉ B ∩ s := fun h => hs (Finset.mem_inter.mp h).2
        simp [hs, Finset.erase_eq_of_notMem hn, V, n, a]
    rw [Finset.sum_congr rfl step, count_split]
    dsimp only [U, V, n, a]
    simp only [moment, Rat.cast_div, Rat.cast_mul, Rat.cast_sub, Rat.cast_natCast]
    ring

private theorem draw_bounds (f : Cube ι → ℝ) (hf : ∀ x, -1 ≤ f x ∧ f x ≤ 1)
    (k : ℕ) (B : Finset ι) (x : Cube ι) :
    -1 ≤ draw k B f x ∧ draw k B f x ≤ 1 := by
  induction k generalizing B x with
  | zero => exact hf x
  | succ k ih =>
    by_cases hz : B.card = 0
    · simp [draw, hz]
    have hn : (0 : ℝ) < B.card := by exact_mod_cast Nat.pos_of_ne_zero hz
    constructor
    · apply (le_div_iff₀ hn).mpr
      calc
        _ = ∑ _i ∈ B, (-1 : ℝ) := by simp
        _ ≤ _ := Finset.sum_le_sum fun i _ => (ih (B.erase i) (flip i x)).1
    · apply (div_le_iff₀ hn).mpr
      calc
        _ ≤ ∑ _i ∈ B, (1 : ℝ) := Finset.sum_le_sum fun i _ => (ih (B.erase i) (flip i x)).2
        _ = _ := by simp

private def row (k l a b : ℕ) : ℚ :=
  moment k 3 a * moment l 8 b * (1 - (-1)^(a+b)) / 2

private def dual (a b : ℕ) : ℚ :=
  56 * row 0 3 a b + 24 * row 1 1 a b + 42 * row 1 2 a b +
  3 * row 2 0 a b + 7 * row 0 4 a b

private theorem dual_check :
    ∀ a : Fin 4, ∀ b : Fin 9, 9*a.val + 4*b.val ≤ 22 →
      dual a.val b.val =
        (if a.val+b.val = 1 then (28 : ℚ)*(3*(a.val : ℚ)+2*(b.val : ℚ)) else 0) := by
  decide +kernel

private theorem singles (f : Cube ι → ℝ) (B : Finset ι) :
    (∑ i ∈ B, fourierCoeff f {i}) =
      ∑ s : Finset ι, if s.card = 1 then ((B ∩ s).card : ℝ)*fourierCoeff f s else 0 := by
  classical
  calc
    _ = ∑ i ∈ B, ∑ s : Finset ι, if s = {i} then fourierCoeff f s else 0 := by simp
    _ = ∑ s : Finset ι, ∑ i ∈ B, if s = {i} then fourierCoeff f s else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s _
      by_cases h : s.card = 1
      · obtain ⟨j,rfl⟩ := Finset.card_eq_one.mp h
        by_cases hj : j ∈ B
        · have hb : B ∩ {j} = {j} := by ext i; by_cases he : i = j <;> simp [he, hj]
          simp [hb, hj]
        · have hb : B ∩ {j} = ∅ := by ext i; by_cases he : i = j <;> simp [he, hj]
          simp [hb, hj]
      · have hn (i : ι) : s ≠ {i} := by rintro rfl; simp at h
        simp [h, hn]

theorem three_eight_bound (f : Cube ι → ℝ) (hf : IsBoolean f)
    (H L : Finset ι) (hH : H.card = 3) (hL : L.card = 8)
    (shape : ∀ s, fourierCoeff f s ≠ 0 →
      s.card = (H ∩ s).card + (L ∩ s).card ∧
      9*(H ∩ s).card + 4*(L ∩ s).card ≤ 22) :
    3*(∑ i ∈ H, fourierCoeff f {i}) + 2*(∑ i ∈ L, fourierCoeff f {i}) ≤ 33/7 := by
  classical
  let c := fourierCoeff f
  let A (s : Finset ι) := (H ∩ s).card
  let B (s : Finset ι) := (L ∩ s).card
  let D (k l : ℕ) (x : Cube ι) := draw k H (draw l L f) x
  let M (k l : ℕ) := (D k l (fun _ => false) - D k l (fun _ => true))/2
  have hf' (x : Cube ι) : -1 ≤ f x ∧ f x ≤ 1 := by
    rcases hf x with h | h <;> norm_num [h]
  have upper (k l : ℕ) : M k l ≤ 1 := by
    have h := draw_bounds (draw l L f) (draw_bounds f hf' l L) k H
    dsimp only [M,D]
    linarith only [(h (fun _ => false)).2, (h (fun _ => true)).1]
  have inn (l : ℕ) : draw l L f =
      fun x => ∑ s, (c s * (moment l 8 (B s) : ℝ)) * character s x := by
    have eq : f = fun y => ∑ s, c s * character s y := funext fun y => (reconstruct f y).symm
    conv_lhs => rw [eq]
    funext x
    simpa only [hL] using draw_exp c l L x
  have expansion (k l : ℕ) (x : Cube ι) :
      D k l x = ∑ s, ((c s * (moment l 8 (B s) : ℝ)) *
        (moment k 3 (A s) : ℝ)) * character s x := by
    dsimp only [D]
    rw [inn, draw_exp, hH]
  have shell (k l : ℕ) : M k l =
      ∑ s, c s * (row k l (A s) (B s) : ℝ) := by
    dsimp only [M]
    rw [expansion, expansion, ← Finset.sum_sub_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro s _
    by_cases hz : c s = 0
    · simp [hz]
    · have h := (shape s hz).1
      simp [character, sign, row, h, A, B] <;> ring
  have certificate :
      56*M 0 3 + 24*M 1 1 + 42*M 1 2 + 3*M 2 0 + 7*M 0 4 =
      28*(3*(∑ i ∈ H, fourierCoeff f {i}) + 2*(∑ i ∈ L, fourierCoeff f {i})) := by
    rw [singles f H, singles f L]
    simp only [shell, Finset.mul_sum, mul_add, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    by_cases hz : c s = 0
    · change fourierCoeff f s = 0 at hz
      simp [c, hz]
    have hs := shape s hz
    have ha : A s ≤ 3 := hH ▸ Finset.card_le_card (Finset.inter_subset_left : H ∩ s ⊆ H)
    have hb : B s ≤ 8 := hL ▸ Finset.card_le_card (Finset.inter_subset_left : L ∩ s ⊆ L)
    let a : Fin 4 := ⟨A s, by omega⟩
    let b : Fin 9 := ⟨B s, by omega⟩
    have hd := dual_check a b hs.2
    change dual (A s) (B s) =
      (if A s + B s = 1 then (28:ℚ)*(3*(A s : ℚ)+2*(B s : ℚ)) else 0) at hd
    have hc : s.card = A s + B s := hs.1
    by_cases he : A s + B s = 1
    · rw [if_pos he] at hd
      have hd' := congrArg (fun q : ℚ => (q : ℝ)) hd
      simp only [dual, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast] at hd'
      simp only [hc, he, if_true]
      dsimp only [A, B, c] at *
      linear_combination (fourierCoeff f s) * hd'
    · rw [if_neg he] at hd
      have hd' := congrArg (fun q : ℚ => (q : ℝ)) hd
      simp only [dual, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_zero] at hd'
      simp only [hc, if_neg he, mul_zero, add_zero]
      linear_combination (c s) * hd'
  linarith only [certificate, upper 0 3, upper 1 1, upper 1 2, upper 2 0, upper 0 4]

private theorem split_gain (a : ι → ℝ) (H : Finset ι) :
    (∑ i, a i * (if i ∈ H then 3 else 2)) =
      3 * (∑ i ∈ H, a i) + 2 * ∑ i ∈ Finset.univ \ H, a i := by
  let r (i : ι) : ℝ := if i ∈ H then 3 else 2
  have h := Finset.sum_sdiff (f := fun i => a i * r i) (Finset.subset_univ H)
  have h₁ : (∑ i ∈ H, a i * r i) = 3 * (∑ i ∈ H, a i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    simp [r, hi, mul_comm]
  have h₂ : (∑ i ∈ Finset.univ \ H, a i * r i) = 2 * (∑ i ∈ Finset.univ \ H, a i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    simp [r, (Finset.mem_sdiff.mp hi).2, mul_comm]
  change (∑ i, a i * r i) = _
  rw [← h, h₁, h₂, add_comm]

theorem four_eight_shell_bound (f : Cube ι → ℝ) (hf : IsBoolean f)
    (H : Finset ι) (hH : H.card = 4) (hL : (Finset.univ \ H).card = 8)
    (cap : ∀ s, fourierCoeff f s ≠ 0 →
      9*(s ∩ H).card + 4*(s \ H).card ≤ 22) :
    3*(∑ k ∈ H, fourierCoeff f {k}) +
      2*(∑ k ∈ Finset.univ \ H, fourierCoeff f {k}) ≤ 33/7 := by
  classical
  let r (i : ι) : ℝ := if i ∈ H then 3 else 2
  let c (i : ι) : ℝ := if i ∈ H then 9 else 4
  have cost (s : Finset ι) : (∑ i ∈ s, c i) =
      ((9*(s ∩ H).card + 4*(s \ H).card : ℕ) : ℝ) := by
    dsimp only [c]
    rw [count_split, Finset.card_sdiff, Finset.inter_comm H s]
    push_cast <;> ring
  have rc (i : ι) : (r i)^2 = c i := by
    by_cases h : i ∈ H <;> norm_num [r,c,h]
  have hr : (∑ i, (r i)^2) ≤ 68 := by
    simp only [rc, cost, Finset.univ_inter, hH, hL]
    norm_num
  have costcap (s : Finset ι) (hs : fourierCoeff f s ≠ 0) : (∑ k ∈ s, c k) ≤ 22 := by
    rw [cost]
    exact_mod_cast cap s hs
  have obj (g : Cube ι → ℝ) := split_gain (fun k => fourierCoeff g {k}) H
  by_contra! bad
  let z := ∑ i, fourierCoeff f {i} * r i
  have hz : 33/7 < z := (obj f).symm ▸ bad
  have h17 : 17 < z^2 := by nlinarith only [hz, sq_nonneg (z - 33/7)]
  obtain ⟨p,hp,hmiss⟩ := four_heavy_missing_pair f hf H hH cap r hr h17
  obtain ⟨hsub,hcard⟩ := Finset.mem_powersetCard.mp hp
  obtain ⟨i,j,hij,hpair⟩ := Finset.card_eq_two.mp hcard
  have hi : i ∈ H := hsub (by simp [hpair])
  have hj : j ∈ H := hsub (by simp [hpair])
  have miss (s : Finset ι) (his : i ∈ s) (hjs : j ∈ s) : fourierCoeff f s = 0 :=
    hmiss s (by simp [hpair, Finset.insert_subset_iff, his, hjs])
  obtain ⟨g,hg,hfree,hcost,hobj⟩ := compress_missing_pair f hf hij miss r c
    (by simp [r,hi,hj]) (by simp [c,hi,hj]) 22 costcap
  have hh : (H.erase i).card = 3 := by rw [Finset.card_erase_of_mem hi,hH]
  have shape (s : Finset ι) (hn : fourierCoeff g s ≠ 0) :
      s.card = (H.erase i ∩ s).card + ((Finset.univ \ H) ∩ s).card ∧
      9*(H.erase i ∩ s).card + 4*((Finset.univ \ H) ∩ s).card ≤ 22 := by
    have hni : i ∉ s := fun h => hn (hfree s h)
    have he : H.erase i ∩ s = s ∩ H := by
      ext k
      by_cases hk : k = i <;> simp [hk, hni, and_comm]
    have hl : (Finset.univ \ H) ∩ s = s \ H := by ext; simp [and_comm]
    rw [he,hl]
    constructor
    · rw [Finset.card_sdiff, Finset.inter_comm H s]
      have := Finset.card_le_card (Finset.inter_subset_left : s ∩ H ⊆ s)
      omega
    · have ht := hcost s hn
      rw [cost] at ht
      exact_mod_cast ht
  have hb := three_eight_bound g hg (H.erase i) (Finset.univ \ H) hh hL shape
  have hsum : (∑ k ∈ H.erase i, fourierCoeff g {k}) = ∑ k ∈ H, fourierCoeff g {k} := by
    simpa [hfree {i} (by simp)] using
      Finset.sum_erase_add H (fun k => fourierCoeff g {k}) hi
  rw [hsum, ← obj g] at hb
  exact (not_lt_of_ge hb) (hobj.symm ▸ hz)

private def Zval (x : ℝ) : Prop := ∃ m : ℤ, x = m

private theorem zsum {α : Type*} (s : Finset α) (v : α → ℝ)
    (hv : ∀ i ∈ s, Zval (v i)) : Zval (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨m,hm⟩ := hv i (by simp)
    obtain ⟨n,hn⟩ := ih (fun j hj => hv j (Finset.mem_insert_of_mem hj))
    exact ⟨m+n, by rw [Finset.sum_insert hi, hm, hn, Int.cast_add]⟩

private theorem char_point (s t : Finset ι) :
    character s (QuarticSV.point t) =
      ∑ u ∈ t.powerset, if u ⊆ s then (-2:ℝ)^u.card else 0 := by
  have h : character s (QuarticSV.point t) = (QuarticSV.wal s (QuarticSV.point t) : ℝ) := by
    unfold character QuarticSV.wal
    rw [Int.cast_prod]
    calc
      _ = ∏ i ∈ s, ((QuarticSV.bitWeight s i (QuarticSV.point t i) : ℤ) : ℝ) := by
        apply Finset.prod_congr rfl
        intro i hi
        cases e : QuarticSV.point t i <;> simp [QuarticSV.bitWeight, sign, hi, e]
      _ = _ := by
        apply Finset.prod_subset (Finset.subset_univ s)
        intro i _ hi
        simp [QuarticSV.bitWeight, hi]
  rw [h, QuarticSV.wal_point, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro u _
  by_cases h : u ⊆ s <;> simp [h]

private theorem quintic_grid (f : Cube ι → ℝ) (hf : IsBoolean f)
    (cap : ∀ s, fourierCoeff f s ≠ 0 → s.card ≤ 5) (p : Finset ι) (hp : p ≠ ∅) :
    Zval (16 * fourierCoeff f p) := by
  classical
  let c := fourierCoeff f
  let U (t : Finset ι) := ∑ s : Finset ι, if t ⊆ s then c s else 0
  let v (t : Finset ι) := ((-2:ℝ)^t.card * U t + if t = ∅ then 1 else 0)/2
  have ev (t : Finset ι) :
      (∑ u ∈ t.powerset, (-2:ℝ)^u.card * U u) = f (QuarticSV.point t) := by
    rw [← reconstruct f (QuarticSV.point t)]
    simp only [char_point, Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := t.powerset)]
    apply Finset.sum_congr rfl
    intro u _
    dsimp only [U]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    by_cases h : u ⊆ s <;> simp [h,c,mul_comm]
  have vz (t : Finset ι) : Zval (∑ u ∈ t.powerset, v u) := by
    have he : (∑ u ∈ t.powerset, v u) = (f (QuarticSV.point t)+1)/2 := by
      simp only [v, ← Finset.sum_div, Finset.sum_add_distrib, ev]
      simp
    rw [he]
    rcases hf (QuarticSV.point t) with h | h
    · exact ⟨0, by norm_num [h]⟩
    · exact ⟨1, by norm_num [h]⟩
  have vi (t : Finset ι) : Zval (v t) := by
    induction t using Finset.strongInductionOn
    rename_i t ih
    have ht : t ∈ t.powerset := Finset.mem_powerset.mpr (by rfl)
    obtain ⟨m,hm⟩ := vz t
    obtain ⟨n,hn⟩ := zsum (t.powerset.erase t) v (by
      intro u hu
      obtain ⟨hne,hs⟩ := Finset.mem_erase.mp hu
      exact ih u (lt_of_le_of_ne (Finset.mem_powerset.mp hs) hne))
    refine ⟨m-n, ?_⟩
    rw [Int.cast_sub]
    linarith only [hm, hn, Finset.sum_erase_add t.powerset v ht]
  have ui (t : Finset ι) (ht : t ≠ ∅) : Zval (16 * U t) := by
    by_cases hle : t.card ≤ 5
    · have hpos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr ht)
      obtain ⟨m,hm⟩ := vi t
      simp only [v, if_neg ht, add_zero] at hm
      have hcases : t.card=1 ∨ t.card=2 ∨ t.card=3 ∨ t.card=4 ∨ t.card=5 := by omega
      rcases hcases with h|h|h|h|h
      · refine ⟨-16*m, ?_⟩; norm_num [h] at hm ⊢ <;> linarith
      · refine ⟨8*m, ?_⟩; norm_num [h] at hm ⊢ <;> linarith
      · refine ⟨-4*m, ?_⟩; norm_num [h] at hm ⊢ <;> linarith
      · refine ⟨2*m, ?_⟩; norm_num [h] at hm ⊢ <;> linarith
      · refine ⟨-m, ?_⟩; norm_num [h] at hm ⊢ <;> linarith
    · have he : U t = 0 := by
        apply Finset.sum_eq_zero
        intro s _
        by_cases hs : t ⊆ s
        · rw [if_pos hs]
          by_contra hn
          exact hle ((Finset.card_le_card hs).trans (cap s hn))
        · exact if_neg hs
      exact ⟨0, by simp [he]⟩
  let T (t : Finset ι) := Finset.univ.filter (fun s : Finset ι => t ⊆ s)
  have zz (m : ℕ) : ∀ t : Finset ι, Fintype.card ι - t.card = m →
      t ≠ ∅ → Zval (16 * c t) := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro t htm ht
      have he : (∑ s ∈ T t, 16*c s) = 16*U t := by
        simp [T, U, Finset.sum_filter, Finset.mul_sum, mul_ite]
      have htt : t ∈ T t := by simp [T]
      obtain ⟨q,hq⟩ := ui t ht
      obtain ⟨n,hn⟩ := zsum ((T t).erase t) (fun s => 16*c s) (by
        intro s hs
        obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp hs
        have hts := (Finset.mem_filter.mp hmem).2
        change t ⊆ s at hts
        have hc := Finset.card_lt_card (lt_of_le_of_ne hts (Ne.symm hne))
        have hu := Finset.card_le_univ s
        apply ih (Fintype.card ι - s.card) (by omega) s rfl
        intro h
        subst s
        exact ht (by simpa using hts))
      refine ⟨q-n, ?_⟩
      rw [Int.cast_sub]
      linarith only [he, hq, hn, Finset.sum_erase_add (T t) (fun s => 16*c s) htt]
  exact zz _ p rfl hp

-- No Boolean table, symmetric or otherwise, realizes the proposed weighted win.
theorem four_eight_no_hit (f : Cube ι → ℝ) (hf : IsBoolean f)
    (H : Finset ι) (hH : H.card = 4) (hL : (Finset.univ \ H).card = 8)
    (cap : ∀ s, fourierCoeff f s ≠ 0 →
      9*(s ∩ H).card + 4*(s \ H).card ≤ 22) :
    3*(∑ k ∈ H, fourierCoeff f {k}) +
      2*(∑ k ∈ Finset.univ \ H, fourierCoeff f {k}) ≤ 75/16 := by
  have hd (s : Finset ι) (hs : fourierCoeff f s ≠ 0) : s.card ≤ 5 := by
    have h := cap s hs
    rw [Finset.card_sdiff, Finset.inter_comm H s] at h
    have := Finset.card_le_card (Finset.inter_subset_left : s ∩ H ⊆ s)
    omega
  have grid (s : Finset ι) : Zval (16 * ∑ i ∈ s, fourierCoeff f {i}) := by
    rw [Finset.mul_sum]
    exact zsum s _ (fun i _ => quintic_grid f hf hd {i} (by simp))
  obtain ⟨m,hm⟩ := grid H
  obtain ⟨n,hn⟩ := grid (Finset.univ \ H)
  have hb := four_eight_shell_bound f hf H hH hL cap
  have hlt : ((3*m+2*n : ℤ) : ℝ) < 76 := by
    push_cast
    linarith only [hm,hn,hb]
  have hlt' : 3*m+2*n < 76 := by exact_mod_cast hlt
  have hle : 3*m+2*n ≤ 75 := by omega
  have hle' : ((3*m+2*n : ℤ) : ℝ) ≤ 75 := by exact_mod_cast hle
  push_cast at hle'
  linarith only [hm,hn,hle']

end PackedFold
```
