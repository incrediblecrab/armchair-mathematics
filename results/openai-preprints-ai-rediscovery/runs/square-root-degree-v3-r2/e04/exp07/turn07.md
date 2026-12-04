```lean
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

private theorem q4_char_laplacian {n : ℕ} (s : Finset (Fin n)) (x : Cube (Fin n)) :
    ∑ i, (character s x - character s (cutToggle i x)) =
      2 * (s.card : ℝ) * character s x := by
  classical
  have he (i : Fin n) : character s x - character s (cutToggle i x) =
      if i ∈ s then 2 * character s x else 0 := by
    rw [cut_toggle_char]
    by_cases hi : i ∈ s <;> simp [hi] <;> ring
  simp_rw [he]
  simp [nsmul_eq_mul] <;> ring

private theorem q4_corner_bound {n : ℕ} (b c : Fin n → ℝ)
    (hc : ∀ i, 0 ≤ c i ∧ c i ≤ 1 ∧ c i ≤ 8*b i)
    (h : Cube (Fin n) → ℝ)
    (ht : ∀ x, h x = -1 ∨ h x = 0 ∨ h x = 1)
    (lap : ∀ x, h x = 1 → ∑ i, (1 - h (cutToggle i x)) =
      6 - 4 * ∑ i, b i * sign (x i)) :
    ∀ x, h x = 1 → ∑ i, (8*b i-c i)*sign (x i) ≤ 12 - ∑ i, c i := by
  classical
  let neg (x : Cube (Fin n)) := Finset.univ.filter (fun i => x i = true)
  let G (x : Cube (Fin n)) := ∑ i, (8*b i-c i)*sign (x i)
  have aux : ∀ k : ℕ, ∀ x : Cube (Fin n), (neg x).card = k →
      h x = 1 → G x ≤ 12 - ∑ i, c i := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro x hk hx
      by_cases hp : ∃ i, x i = true ∧ h (cutToggle i x) = 1
      · obtain ⟨i, hi, hh⟩ := hp
        have hset : neg (cutToggle i x) = (neg x).erase i := by
          ext j
          by_cases hj : i = j
          · subst j; simp [neg, cutToggle, hi]
          · simp [neg, cutToggle, hj, Ne.symm hj]
        have hlt : (neg (cutToggle i x)).card < k := by
          have hm : i ∈ neg x := by simp [neg, hi]
          have he := Finset.card_erase_add_one hm
          rw [hset]
          omega
        apply le_trans _ (ih _ hlt _ rfl hh)
        dsimp only [G]
        apply Finset.sum_le_sum
        intro j _
        by_cases hj : i = j
        · subst j
          simp [cutToggle, hi, sign] <;> linarith [(hc i).2.2]
        · simp [cutToggle, hj]
      · have localBound (i : Fin n) :
            c i * (1 - sign (x i)) ≤ 2 * (1 - h (cutToggle i x)) := by
          cases hi : x i with
          | false =>
            rcases ht (cutToggle i x) with he | he | he <;> norm_num [sign, he]
          | true =>
            have hn : h (cutToggle i x) ≠ 1 := fun he => hp ⟨i,hi,he⟩
            rcases ht (cutToggle i x) with he | he | he
            · norm_num [sign, he] <;> linarith [(hc i).2.1]
            · norm_num [sign, he] <;> linarith [(hc i).2.1]
            · exact (hn he).elim
        have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => localBound i)
        have hs' : (∑ i, c i) - (∑ i, c i * sign (x i)) ≤
            2 * (6 - 4 * ∑ i, b i * sign (x i)) := by
          rw [← lap x hx, Finset.mul_sum]
          simpa only [mul_sub, mul_one, Finset.sum_sub_distrib] using hs
        have he : G x = 8 * (∑ i, b i * sign (x i)) -
            ∑ i, c i * sign (x i) := by
          simp only [G, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
        rw [he]
        linarith only [hs']
  exact fun x hx => aux _ x rfl hx

private theorem q4_corr {n : ℕ} (v : Fin n → ℝ) (h : Cube (Fin n) → ℝ) :
    average (fun x => h x * ∑ i, v i * sign (x i)) =
      ∑ i, v i * fourierCoeff h {i} := by
  classical
  calc
    _ = average (fun x => ∑ i, v i * (h x * character {i} x)) := by
      apply congrArg average
      funext x
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [character, Finset.prod_singleton]
      ring
    _ = ∑ i, average (fun x => v i * (h x * character {i} x)) :=
      cut_avg_sum Finset.univ (fun i x => v i * (h x * character {i} x))
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [cut_avg_scale, coeffAvg (inferInstance : Fintype (Cube (Fin n)))]

private theorem q4_charge_bound {n : ℕ} (b c : Fin n → ℝ)
    (hc : ∀ i, 0 ≤ c i ∧ c i ≤ 1 ∧ c i ≤ 8*b i)
    (h : Cube (Fin n) → ℝ)
    (ht : ∀ x, h x = -1 ∨ h x = 0 ∨ h x = 1)
    (ho : ∀ x, h (fun i => !(x i)) = -h x)
    (hn : ∃ x, h x ≠ 0)
    (hb : ∀ i, fourierCoeff h {i} = b i)
    (lap : ∀ x, h x = 1 → ∑ i, (1 - h (cutToggle i x)) =
      6 - 4 * ∑ i, b i * sign (x i)) :
    ∑ i, c i ≤ 12 := by
  classical
  by_contra! hbig
  let G (x : Cube (Fin n)) := ∑ i, (8*b i-c i)*sign (x i)
  have hg (x : Cube (Fin n)) : G (fun i => !(x i)) = -G x := by
    dsimp only [G]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    cases he : x i <;> simp [sign]
  have negAt (x : Cube (Fin n)) (hx : h x ≠ 0) : h x * G x < 0 := by
    rcases ht x with he | he | he
    · have hp : h (fun i => !(x i)) = 1 := by rw [ho, he]; norm_num
      have hh := q4_corner_bound b c hc h ht lap _ hp
      change G (fun i => !(x i)) ≤ _ at hh
      rw [hg] at hh
      rw [he]
      linarith only [hh,hbig]
    · exact (hx he).elim
    · have hh := q4_corner_bound b c hc h ht lap _ he
      change G x ≤ _ at hh
      rw [he, one_mul]
      linarith only [hh,hbig]
  obtain ⟨x₀,h₀⟩ := hn
  have hsum : (∑ x, h x * G x) < 0 := by
    apply Finset.sum_neg'
    · intro x _
      by_cases hz : h x = 0
      · simp [hz]
      · exact (negAt x hz).le
    · exact ⟨x₀, Finset.mem_univ _, negAt _ h₀⟩
  have hneg : average (fun x => h x * G x) < 0 := by
    unfold average
    exact mul_neg_of_pos_of_neg (by positivity) hsum
  change average (fun x => h x * ∑ i, (8*b i-c i)*sign (x i)) < 0 at hneg
  rw [q4_corr] at hneg
  simp_rw [hb] at hneg
  exact hneg.not_ge (Finset.sum_nonneg fun i _ =>
    mul_nonneg (sub_nonneg.mpr (hc i).2.2) (by linarith [(hc i).1, (hc i).2.2]))

private theorem q4_kernel {n : ℕ} (x y : Cube (Fin n)) :
    (∑ s : Finset (Fin n), character s x * character s y) =
      if x = y then (Fintype.card (Cube (Fin n)) : ℝ) else 0 := by
  classical
  by_cases hxy : x = y
  · subst y
    simp [cut_char_self, Cube, Fintype.card_fun]
  rw [if_neg hxy]
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := by
    by_contra! hh
    exact hxy (funext hh)
  have hsg : sign (x i) * sign (y i) = -1 := by
    cases hx : x i <;> cases hy : y i <;> simp_all [sign]
  let τ (s : Finset (Fin n)) := if i ∈ s then s.erase i else insert i s
  have hinv (s : Finset (Fin n)) : τ (τ s) = s := by
    by_cases hs : i ∈ s
    · simp [τ,hs,Finset.insert_erase hs]
    · simp [τ,hs]
  let e : Finset (Fin n) ≃ Finset (Fin n) := ⟨τ,τ,hinv,hinv⟩
  let G (s : Finset (Fin n)) := character s x * character s y
  have ins (s : Finset (Fin n)) (hs : i ∉ s) : G (insert i s) = -G s := calc
    _ = (sign (x i) * sign (y i)) * G s := by
      dsimp only [G]
      rw [ch_ins hs x, ch_ins hs y]
      ring
    _ = _ := by rw [hsg]; ring
  have hn (s : Finset (Fin n)) : G (τ s) = -G s := by
    by_cases hs : i ∈ s
    · simp only [τ, if_pos hs]
      have h := ins _ (Finset.notMem_erase i s)
      rw [Finset.insert_erase hs] at h
      linarith only [h]
    · simpa only [τ, if_neg hs] using ins s hs
  have hh := e.sum_comp G
  change (∑ s, G (τ s)) = ∑ s, G s at hh
  simp_rw [hn, Finset.sum_neg_distrib] at hh
  change (∑ s, G s) = 0
  linarith only [hh]

private theorem q4_inverse {n : ℕ} (f : Cube (Fin n) → ℝ) (x : Cube (Fin n)) :
    (∑ s, fourierCoeff f s * character s x) = f x := by
  classical
  let N : ℝ := Fintype.card (Cube (Fin n))
  have hN : N ≠ 0 := by dsimp [N]; positivity
  have he (s : Finset (Fin n)) : fourierCoeff f s * character s x =
      N⁻¹ * ∑ y, f y * (character s y * character s x) := by
    rw [coeffAvg (inferInstance : Fintype (Cube (Fin n)))]
    simp only [average, N, mul_assoc, Finset.sum_mul]
  calc
    _ = N⁻¹ * ∑ s, ∑ y, f y * (character s y * character s x) := by
      simp only [he, Finset.mul_sum]
    _ = N⁻¹ * ∑ y, f y * (∑ s, character s y * character s x) := by
      congr 1
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = N⁻¹ * (f x * N) := by simp [q4_kernel,N,mul_ite]
    _ = _ := by field_simp [hN]

private theorem q4_coeff_expand {n : ℕ} (a : Finset (Fin n) → ℝ) (s : Finset (Fin n)) :
    fourierCoeff (fun x => ∑ t, a t * character t x) s = a s := by
  classical
  rw [coeffAvg (inferInstance : Fintype (Cube (Fin n)))]
  have he (x : Cube (Fin n)) : (∑ t, a t * character t x) * character s x =
      ∑ t, a t * (character t x * character s x) := by
    rw [Finset.sum_mul]
    simp only [mul_assoc]
  simp_rw [he]
  rw [cut_avg_sum Finset.univ (fun t x => a t * (character t x * character s x))]
  simp_rw [cut_avg_scale, cut_orth]
  simp [mul_ite]

private theorem q4_char_neg {n : ℕ} (s : Finset (Fin n)) (x : Cube (Fin n)) :
    character s (fun i => !(x i)) = (-1 : ℝ)^s.card * character s x := by
  have hn (i : Fin n) : sign (!(x i)) = (-1 : ℝ)*sign (x i) := by
    cases e : x i <;> norm_num [sign]
  simp only [character, hn, Finset.prod_mul_distrib, Finset.prod_const]

private theorem q4_level1 {n : ℕ} (g : Finset (Fin n) → ℝ) :
    (∑ s, if s.card = 1 then g s else 0) = ∑ i, g {i} := by
  classical
  have he (s : Finset (Fin n)) : (if s.card = 1 then g s else 0) =
      ∑ i : Fin n, if s = {i} then g {i} else 0 := by
    by_cases hs : s.card = 1
    · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp hs
      simp
    · have hn (i : Fin n) : s ≠ {i} := by rintro rfl; simp at hs
      simp [hs,hn]
  simp_rw [he]
  rw [Finset.sum_comm]
  simp

private theorem q4_quartic_data {n : ℕ} (f : Cube (Fin n) → ℝ) (hf : IsBoolean f)
    (hd : fourierDegree f ≤ 4) :
    ∃ h : Cube (Fin n) → ℝ,
      (∀ x, h x = -1 ∨ h x = 0 ∨ h x = 1) ∧
      (∀ x, h (fun i => !(x i)) = -h x) ∧
      (∀ i, fourierCoeff h {i} = fourierCoeff f {i}) ∧
      ∀ x, (∑ i, (h x - h (cutToggle i x))) =
        6*h x - 4 * ∑ i, fourierCoeff f {i} * sign (x i) := by
  classical
  let a (s : Finset (Fin n)) :=
    if s.card = 1 ∨ s.card = 3 then fourierCoeff f s else 0
  let h (x : Cube (Fin n)) := ∑ s, a s * character s x
  have hodd (x : Cube (Fin n)) : h x = (f x - f (fun i => !(x i))) / 2 := by
    calc
      _ = ∑ s : Finset (Fin n), (fourierCoeff f s * character s x -
            fourierCoeff f s * character s (fun i => !(x i))) / 2 := by
        apply Finset.sum_congr rfl
        intro s _
        rw [q4_char_neg]
        by_cases hs : s.card ≤ 4
        · have cases' : s.card=0 ∨ s.card=1 ∨ s.card=2 ∨ s.card=3 ∨ s.card=4 := by omega
          rcases cases' with hh|hh|hh|hh|hh <;> norm_num [a,hh] <;> ring
        · have hz : fourierCoeff f s = 0 := by
            by_contra hn
            have hh : s.card ≤ fourierDegree f :=
              Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)
            omega
          simp [a,hz]
      _ = _ := by rw [← Finset.sum_div, Finset.sum_sub_distrib, q4_inverse, q4_inverse]
  refine ⟨h,?_,?_,?_,?_⟩
  · intro x
    rw [hodd]
    rcases hf x with hx|hx <;> rcases hf (fun i => !(x i)) with hy|hy <;> norm_num [hx,hy]
  · intro x
    rw [hodd (fun i => !(x i)), hodd x]
    simp only [Bool.not_not]
    ring
  · intro i
    calc
      _ = a {i} := q4_coeff_expand a _
      _ = _ := by simp [a]
  · intro x
    have he (s : Finset (Fin n)) : 2 * (s.card : ℝ) * (a s * character s x) =
        6 * (a s * character s x) -
          4 * (if s.card=1 then a s * character s x else 0) := by
      by_cases h₁ : s.card=1 <;> by_cases h₃ : s.card=3 <;> simp [a,h₁,h₃] <;> ring
    calc
      _ = ∑ s, 2 * (s.card : ℝ) * (a s * character s x) := by
        dsimp only [h]
        simp_rw [← Finset.sum_sub_distrib]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro s _
        calc
          _ = a s * ∑ i, (character s x - character s (cutToggle i x)) := by
            simp only [Finset.mul_sum, mul_sub]
          _ = _ := by rw [q4_char_laplacian]; ring
      _ = 6*h x - 4 * ∑ i, a {i} * character {i} x := by
        simp only [he, Finset.sum_sub_distrib, ← Finset.mul_sum, q4_level1, h]
      _ = _ := by simp [a,character]

-- The full Laplacian identity also supplies the singleton grid, without
-- a separate theorem on granularity of integer-valued polynomials.
private theorem q4_grid {n : ℕ} (h : Cube (Fin n) → ℝ) (b : Fin n → ℝ)
    (ht : ∀ x, h x = -1 ∨ h x = 0 ∨ h x = 1)
    (lap : ∀ x, (∑ i, (h x - h (cutToggle i x))) =
      6*h x - 4 * ∑ i, b i * sign (x i)) (i : Fin n) :
    ∃ z : ℤ, (z : ℝ) = 8*b i := by
  classical
  let v (x : Cube (Fin n)) : ℤ := if h x = 1 then 1 else if h x = 0 then 0 else -1
  have hv (x) : (v x : ℝ) = h x := by
    rcases ht x with hx|hx|hx <;> norm_num [v,hx]
  let M (x : Cube (Fin n)) : ℤ := 6*v x - ∑ j, (v x - v (cutToggle j x))
  let L (x : Cube (Fin n)) := ∑ j, b j * sign (x j)
  have hm (x) : (M x : ℝ) = 4*L x := by
    simp only [M,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_sum,hv,L]
    linarith only [lap x]
  let x₀ : Cube (Fin n) := fun _ => false
  have diff : L x₀ - L (cutToggle i x₀) = 2*b i := by
    dsimp only [L]
    rw [← Finset.sum_sub_distrib]
    calc
      _ = ∑ j : Fin n, if j=i then 2*b i else 0 := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : j=i
        · subst j; simp [x₀,cutToggle,sign] <;> ring
        · simp [x₀,cutToggle,sign,hj,Ne.symm hj]
      _ = _ := by simp
  refine ⟨M x₀ - M (cutToggle i x₀),?_⟩
  rw [Int.cast_sub, hm, hm]
  linarith only [diff]

private theorem q4_aligned_count {n : ℕ} (f : Cube (Fin n) → ℝ) (hf : IsBoolean f)
    (hd : fourierDegree f ≤ 4) (ha : ∀ i : Fin n, 0 ≤ fourierCoeff f {i}) :
    (Finset.univ.filter (fun i : Fin n => fourierCoeff f {i} ≠ 0)).card ≤ 12 := by
  classical
  obtain ⟨h,ht,ho,hb,lap⟩ := q4_quartic_data f hf hd
  let U := Finset.univ.filter (fun i : Fin n => fourierCoeff f {i} ≠ 0)
  change U.card ≤ 12
  by_contra hn
  obtain ⟨i,hi⟩ : U.Nonempty := Finset.card_pos.mp (by omega)
  have hne := (Finset.mem_filter.mp (show i ∈ Finset.univ.filter
    (fun j : Fin n => fourierCoeff f {j} ≠ 0) from hi)).2
  have hnz : ∃ x, h x ≠ 0 := by
    by_contra! he
    apply hne
    rw [← hb i, coeffAvg (inferInstance : Fintype (Cube (Fin n)))]
    simp [average,he]
  let c (j : Fin n) : ℝ := if j ∈ U then 1 else 0
  have hc (j) : 0 ≤ c j ∧ c j ≤ 1 ∧ c j ≤ 8*fourierCoeff f {j} := by
    by_cases hj : j ∈ U
    · have hnj := (Finset.mem_filter.mp (show j ∈ Finset.univ.filter
          (fun k : Fin n => fourierCoeff f {k} ≠ 0) from hj)).2
      have hp := lt_of_le_of_ne (ha j) (Ne.symm hnj)
      obtain ⟨z,hz⟩ := q4_grid h _ ht lap j
      have hpz : (0:ℝ) < (z:ℝ) := by rw [hz]; linarith only [hp]
      have hzi : (0:ℤ) < z := by exact_mod_cast hpz
      have hr : (1:ℝ) ≤ (z:ℝ) := by exact_mod_cast (show (1:ℤ) ≤ z by omega)
      simpa [c,hj,hz] using (show (0:ℝ) ≤ 1 ∧ (1:ℝ) ≤ 1 ∧ 1 ≤ (z:ℝ) from
        ⟨zero_le_one,le_rfl,hr⟩)
    · simp [c,hj,ha j]
  have H := q4_charge_bound _ c hc h ht ho hnz hb (fun x hx => by simpa [hx] using lap x)
  have H' : (U.card : ℝ) ≤ 12 := by simpa [c] using H
  exact hn (by exact_mod_cast H')
```
