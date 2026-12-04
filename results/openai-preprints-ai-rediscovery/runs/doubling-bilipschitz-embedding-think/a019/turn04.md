```lean
open scoped BigOperators

private theorem trackClockSelection
    {ι : Type*} (N H : ℕ) (K : ℝ) (hK : 0 ≤ K)
    (clock z : ι → ℕ → ℝ) (hc : ∀ i, Monotone (clock i))
    (hstart : ∀ i, z i 0 ≤ 0) (hend : ∀ i, (H : ℝ) ≤ z i N)
    (hrise : ∀ i, ∀ n < N, z i (n+1) ≤ z i n + 1)
    (lag : ι → ι → ℕ) (skew : ι → ι → ℝ)
    (hmatch : ∀ i j, ∀ n ≤ N, ∃ m ≤ N,
      clock i m ≤ clock j n + skew i j ∧ z j n - (lag i j : ℝ) ≤ z i m) :
    ∃ q : ι → ℕ → ℕ, ∃ bad : ι → Finset ℕ,
      (∀ i, ((bad i).card : ℝ) * K ≤ clock i N - clock i 0) ∧
      ∀ s : ℕ, 0 < s → s ≤ H →
        (∀ i, q i s ≤ N ∧ (s : ℝ) ≤ z i (q i s) ∧
          z i (q i s) < (s : ℝ) + 1) ∧
        ∀ i, s ∉ bad i → ∀ j,
          clock i (q i s) ≤ clock j (q j s) + skew i j + K * (lag i j : ℝ) := by
  classical
  let ok (i : ι) (s n : ℕ) : Prop := s = 0 ∨ ((min s H : ℕ) : ℝ) ≤ z i n
  have top (i : ι) (s : ℕ) : ok i s N := by
    apply Or.inr
    exact (show ((min s H : ℕ) : ℝ) ≤ (H : ℝ) by
      exact_mod_cast min_le_right s H).trans (hend i)
  have ex (i : ι) (s : ℕ) : ∃ n, ok i s n := ⟨N, top i s⟩
  let q (i : ι) (s : ℕ) := Nat.find (ex i s)
  have spec (i : ι) (s : ℕ) : ok i s (q i s) := Nat.find_spec (ex i s)
  have least (i : ι) (s n : ℕ) (h : ok i s n) : q i s ≤ n :=
    Nat.find_min' (ex i s) h
  have qb (i : ι) (s : ℕ) : q i s ≤ N := least i s N (top i s)
  have q0 (i : ι) : q i 0 = 0 := by
    have h := least i 0 0 (Or.inl rfl)
    omega
  have qm (i : ι) : Monotone (q i) := by
    intro a b hab
    apply least
    rcases spec i b with hb | hb
    · exact Or.inl (by omega)
    · apply Or.inr
      exact (show ((min a H : ℕ) : ℝ) ≤ ((min b H : ℕ) : ℝ) by
        exact_mod_cast (show min a H ≤ min b H by omega)).trans hb
  have hit (i : ι) {s : ℕ} (hs : 0 < s) (hH : s ≤ H) :
      (s : ℝ) ≤ z i (q i s) := by
    rcases spec i s with h | h
    · omega
    · simpa only [min_eq_left hH] using h

  let u (i : ι) (s : ℕ) := clock i (q i s)
  let cap (i : ι) : ℕ → ℝ := Nat.rec (u i 0)
    (fun s prev => min (u i (s+1)) (prev + K))
  have cs (i : ι) (s : ℕ) :
      cap i (s+1) = min (u i (s+1)) (cap i s + K) := rfl
  have cle (i : ι) (s : ℕ) : cap i s ≤ u i s := by
    cases s with
    | zero => exact le_rfl
    | succ s => exact min_le_left _ _
  have inc (i : ι) (s : ℕ) : cap i s ≤ cap i (s+1) := by
    rw [cs]
    exact le_min ((cle i s).trans (hc i (qm i (Nat.le_succ s)))) (by linarith)
  have slope (i : ι) (a t : ℕ) (hat : a ≤ t) :
      cap i t ≤ cap i a + ((t : ℝ) - (a : ℝ)) * K := by
    induction t with
    | zero =>
      have he : a = 0 := by omega
      simp [he]
    | succ t ih =>
      by_cases h : a ≤ t
      · have h₁ := ih h
        have h₂ : cap i (t+1) ≤ cap i t + K := min_le_right _ _
        simp only [Nat.cast_succ]
        nlinarith only [h₁, h₂]
      · have he : a = t+1 := by omega
        simp [he]

  let late (i : ι) (t : ℕ) : Prop := cap i t ≠ u i t
  let dec (i : ι) (t : ℕ) : Decidable (late i t) :=
    Classical.propDecidable (late i t)
  let fee (i : ι) (t : ℕ) : ℝ := @ite ℝ (late i t) (dec i t) K 0
  have charge (i : ι) (s : ℕ) :
      fee i (s+1) ≤ cap i (s+1) - cap i s := by
    by_cases h : late i (s+1)
    · have he : cap i (s+1) = cap i s + K := by
        by_cases h' : u i (s+1) ≤ cap i s + K
        · exact (h ((cs i s).trans (min_eq_left h'))).elim
        · exact (cs i s).trans (min_eq_right (le_of_not_ge h'))
      simp only [fee, if_pos h]
      linarith only [he]
    · simpa only [fee, if_neg h] using sub_nonneg.mpr (inc i s)
  have total (i : ι) (s : ℕ) :
      (∑ t ∈ Finset.range (s+1), fee i t) ≤ cap i s - cap i 0 := by
    induction s with
    | zero =>
      have hz : ¬ late i 0 := fun h => h rfl
      simp [fee, hz]
    | succ s ih =>
      rw [Finset.sum_range_succ]
      linarith only [ih, charge i s]

  let bad (i : ι) : Finset ℕ :=
    @Finset.filter ℕ (late i) (dec i) (Finset.range (H+1))
  refine ⟨q, bad, ?_, ?_⟩
  · intro i
    calc
      ((bad i).card : ℝ) * K = ∑ _t ∈ bad i, K := by simp [nsmul_eq_mul]
      _ = ∑ t ∈ Finset.range (H+1), fee i t := by
        simp only [bad, Finset.sum_filter, fee]
      _ ≤ cap i H - cap i 0 := total i H
      _ ≤ clock i N - clock i 0 := by
        have ht : cap i H ≤ clock i N := (cle i H).trans (hc i (qb i H))
        have hz : cap i 0 = clock i 0 := by
          change clock i (q i 0) = clock i 0
          rw [q0]
        linarith only [ht, hz]
  · intro s hs hH
    constructor
    · intro i
      refine ⟨qb i s, hit i hs hH, ?_⟩
      cases e : q i s with
      | zero =>
        have hn : (0 : ℝ) ≤ (s : ℝ) := by positivity
        linarith only [hstart i, hn]
      | succ n =>
        have hn : n < N := by
          have h := qb i s
          omega
        have hlo : z i n < (s : ℝ) := by
          by_contra h
          have hok : ok i s n := Or.inr (by
            rw [min_eq_left hH]
            exact le_of_not_gt h)
          have hq := least i s n hok
          omega
        linarith only [hrise i n hn, hlo]
    · intro i hi j
      have he : cap i s = u i s := by
        by_contra h
        apply hi
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), show late i s from h⟩
      obtain ⟨m, _, ht, hz⟩ := hmatch i j (q j s) (qb j s)
      have hok : ok i (s - lag i j) m := by
        by_cases h : s ≤ lag i j
        · exact Or.inl (Nat.sub_eq_zero_of_le h)
        · apply Or.inr
          rw [min_eq_left (show s - lag i j ≤ H by omega),
            Nat.cast_sub (show lag i j ≤ s by omega)]
          linarith only [hit j hs hH, hz]
      have hback : u i (s - lag i j) ≤ u j s + skew i j :=
        (hc i (least i _ m hok)).trans ht
      have hgap : (s : ℝ) - ((s - lag i j : ℕ) : ℝ) ≤ (lag i j : ℝ) := by
        have h : (s : ℝ) ≤ ((s - lag i j : ℕ) : ℝ) + (lag i j : ℝ) := by
          exact_mod_cast (show s ≤ s - lag i j + lag i j by omega)
        linarith only [h]
      change u i s ≤ u j s + skew i j + K * (lag i j : ℝ)
      nlinarith only [he, slope i (s - lag i j) s (Nat.sub_le ..),
        cle i (s - lag i j), hback, mul_le_mul_of_nonneg_right hgap hK]

private theorem trackMajorityLevel {I : Type*} [Fintype I] [Nonempty I]
    (H : ℕ) (bad : I → Finset ℕ) (rare : ∀ i, 2*(bad i).card < H) :
    ∃ s : ℕ, 0 < s ∧ s ≤ H ∧ ∃ A : Finset I,
      Fintype.card I < 2*A.card ∧ ∀ i ∈ A, s ∉ bad i := by
  classical
  let levels := Finset.Icc 1 H
  have hcard : levels.card = H := by simp [levels, Nat.card_Icc]
  let B (s : ℕ) := Finset.univ.filter (fun i : I => s ∈ bad i)
  have ones {β : Type*} (F : Finset β) (p : β → Prop) [DecidablePred p] :
      (∑ x ∈ F, if p x then (1:ℕ) else 0) = (F.filter p).card := by
    calc
      _ = ∑ _x ∈ F.filter p, (1:ℕ) := by rw [Finset.sum_filter]
      _ = _ := by simp
  have count : (∑ s ∈ levels, (B s).card) ≤ ∑ i : I, (bad i).card := by
    calc
      _ = ∑ s ∈ levels, ∑ i : I, if s ∈ bad i then (1:ℕ) else 0 := by
        simp only [ones, B]
      _ = ∑ i : I, ∑ s ∈ levels, if s ∈ bad i then (1:ℕ) else 0 :=
        Finset.sum_comm
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i _
        rw [ones]
        exact Finset.card_le_card (fun s hs => (Finset.mem_filter.mp hs).2)
  have small : 2*(∑ i : I, (bad i).card) < Fintype.card I * H := by
    rw [Finset.mul_sum]
    calc
      _ < ∑ _i : I, H := Finset.sum_lt_sum (fun i _ => (rare i).le)
        ⟨Classical.arbitrary I, Finset.mem_univ _, rare _⟩
      _ = _ := by simp [nsmul_eq_mul]
  obtain ⟨s, hs, hsB⟩ : ∃ s ∈ levels, 2*(B s).card < Fintype.card I := by
    by_contra! h
    have lo : (∑ _s ∈ levels, Fintype.card I) ≤ ∑ s ∈ levels, 2*(B s).card :=
      Finset.sum_le_sum h
    have lo' : H * Fintype.card I ≤ 2*(∑ s ∈ levels, (B s).card) := by
      simpa only [Finset.sum_const, nsmul_eq_mul, hcard, Finset.mul_sum] using lo
    exact (not_le_of_gt small) (by
      rw [Nat.mul_comm (Fintype.card I) H]
      exact lo'.trans (Nat.mul_le_mul_left 2 count))
  have hs' : 1 ≤ s ∧ s ≤ H := Finset.mem_Icc.mp hs
  refine ⟨s, hs'.1, hs'.2, Finset.univ \ B s, ?_, ?_⟩
  · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    omega
  · intro i hi h
    exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)

/-- A family of tracks shadowing one another at the transverse distance has
a majority transversal in a single target hyperplane. Matching indices need
not agree, and the loss does not depend on the number of tracks or samples. -/
theorem staggered_track_hyperplane_minor
    {I E : Type*} [Fintype I] [Nonempty I] [MetricSpace I]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (N H : ℕ) (hH : 0 < H) (D K R : ℝ) (hD : 1 ≤ D) (hK : 0 < K) (hR : 0 ≤ R)
    (p : I → ℕ → E) (clock : I → ℕ → ℝ) (a b : E)
    (hc : ∀ i, Monotone (clock i))
    (budget : ∀ i, 2*(clock i N - clock i 0) < (H : ℝ)*K)
    (start : ∀ i, dist (p i 0) a ≤ R) (finish : ∀ i, dist (p i N) b ≤ R)
    (span : (H : ℝ) + 2*R ≤ dist b a)
    (step : ∀ i, ∀ n < N, dist (p i (n+1)) (p i n) ≤ 1)
    (along : ∀ i n m, n ≤ N → m ≤ N →
      dist (p i n) (p i m) ≤ |clock i n - clock i m|)
    (shadow : ∀ i j, ∀ n ≤ N, ∃ m ≤ N,
      dist (p i m) (p j n) ≤ dist i j ∧ |clock i m - clock j n| ≤ dist i j)
    (cross : ∀ i j n m, n ≤ N → m ≤ N → dist i j ≤ D * dist (p i n) (p j m))
    (mesh : ∀ i j : I, i ≠ j → 2*D ≤ dist i j) :
    ∃ (A : Finset I) (e : E) (g : I → E),
      Fintype.card I < 2*A.card ∧ ‖e‖ = 1 ∧ (∀ i, inner ℝ (g i) e = 0) ∧
      ∀ i ∈ A, ∀ j ∈ A,
        dist i j ≤ 2*D*dist (g i) (g j) ∧
        dist (g i) (g j) ≤ (4+2*K)*dist i j := by
  classical
  let v := b-a
  have hv : 0 < ‖v‖ := by
    have ht : (H : ℝ) + 2*R ≤ ‖v‖ := by simpa only [v, dist_eq_norm] using span
    have hH' : (0 : ℝ) < H := by exact_mod_cast hH
    linarith
  let e := ‖v‖⁻¹ • v
  have he : ‖e‖ = 1 := by
    simp [e, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv), hv.ne']
  have axis : inner ℝ b e - inner ℝ a e = dist b a := by
    rw [← inner_sub_left, dist_eq_norm]
    change inner ℝ v (‖v‖⁻¹ • v) = ‖v‖
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hv.ne'] <;> ring
  have ip (x y : E) : inner ℝ x e - inner ℝ y e ≤ dist x y := by
    rw [← inner_sub_left, dist_eq_norm]
    simpa only [he, mul_one] using real_inner_le_norm (x-y) e
  let t := inner ℝ a e + R
  let z (i : I) (n : ℕ) := inner ℝ (p i n) e - t
  have z0 (i : I) : z i 0 ≤ 0 := by
    dsimp only [z, t]
    linarith only [ip (p i 0) a, start i]
  have zN (i : I) : (H : ℝ) ≤ z i N := by
    have ht := ip b (p i N)
    rw [dist_comm b (p i N)] at ht
    dsimp only [z, t]
    linarith only [ht, finish i, axis, span]
  have zs (i : I) (n : ℕ) (hn : n < N) : z i (n+1) ≤ z i n + 1 := by
    dsimp only [z]
    linarith only [ip (p i (n+1)) (p i n), step i n hn]

  have lex (i j : I) : ∃ n : ℕ, dist i j ≤ (n : ℝ) := exists_nat_ge _
  let lag (i j : I) := Nat.find (lex i j)
  have lb (i j : I) : dist i j ≤ (lag i j : ℝ) := Nat.find_spec (lex i j)
  have ub (i j : I) : (lag i j : ℝ) ≤ dist i j + 1 := by
    cases eqn : lag i j with
    | zero =>
      simp only [Nat.cast_zero]
      linarith only [show 0 ≤ dist i j from dist_nonneg]
    | succ n =>
      have hn : ¬ dist i j ≤ (n : ℝ) := by
        intro h
        have hl : lag i j ≤ n := Nat.find_min' (lex i j) h
        omega
      rw [Nat.cast_succ]
      linarith
  have match' (i j : I) (n : ℕ) (hn : n ≤ N) : ∃ m ≤ N,
      clock i m ≤ clock j n + dist i j ∧ z j n - (lag i j : ℝ) ≤ z i m := by
    obtain ⟨m, hm, hd, ht⟩ := shadow i j n hn
    have hp := ip (p j n) (p i m)
    rw [dist_comm (p j n) (p i m)] at hp
    refine ⟨m, hm, ?_, ?_⟩
    · linarith only [(abs_le.mp ht).2]
    · dsimp only [z]
      linarith only [lb i j, hd, hp]
  obtain ⟨q, bad, spend, cover⟩ :=
    trackClockSelection N H K hK.le clock z hc z0 zN zs lag (fun i j => dist i j) match'
  have rare (i : I) : 2*(bad i).card < H := by
    by_contra! h
    have hh : (H : ℝ) ≤ 2*((bad i).card : ℝ) := by exact_mod_cast h
    nlinarith only [spend i, budget i, mul_le_mul_of_nonneg_right hh hK.le]
  obtain ⟨s, hs, htop, A, majority, clean⟩ := trackMajorityLevel H bad rare
  obtain ⟨hit, sync⟩ := cover s hs htop
  let x (i : I) := p i (q i s)
  let g (i : I) := x i - (inner ℝ (x i) e) • e
  have ee : inner ℝ e e = 1 := by simp [real_inner_self_eq_norm_sq, he]
  have slab (i : I) : (s : ℝ) ≤ inner ℝ (x i) e - t ∧
      inner ℝ (x i) e - t < (s : ℝ) + 1 := (hit i).2
  have time_le (i j : I) (hi : i ∈ A) (hne : i ≠ j) :
      clock i (q i s) ≤ clock j (q j s) + (1+2*K)*dist i j := by
    have hlag : (lag i j : ℝ) ≤ 2*dist i j := by
      linarith only [ub i j, mesh i j hne, hD]
    nlinarith only [sync i (clean i hi) j, mul_le_mul_of_nonneg_left hlag hK.le]

  refine ⟨A, e, g, majority, he, ?_, ?_⟩
  · intro i
    simp [g, inner_sub_left, real_inner_smul_left, ee]
  · intro i hi j hj
    by_cases hij : i = j
    · subst j
      simp
    have t₁ := time_le i j hi hij
    have t₂ := time_le j i hj hij.symm
    rw [dist_comm j i] at t₂
    obtain ⟨m, hm, hd, ht⟩ := shadow i j (q j s) (hit j).1
    have dt : |clock i (q i s) - clock i m| ≤ (2+2*K)*dist i j := by
      apply abs_le.mpr
      constructor <;> nlinarith only [t₁, t₂, (abs_le.mp ht).1, (abs_le.mp ht).2]
    have xu : dist (x i) (x j) ≤ (3+2*K)*dist i j := by
      have h₁ := (along i (q i s) m (hit i).1 hm).trans dt
      change dist (p i (q i s)) (p j (q j s)) ≤ _
      nlinarith only [h₁, hd, dist_triangle (p i (q i s)) (p i m) (p j (q j s))]
    have xl : dist i j ≤ D * dist (x i) (x j) :=
      cross i j _ _ (hit i).1 (hit j).1
    let w := (inner ℝ (x i) e - inner ℝ (x j) e) • e
    have ew : ‖w‖ ≤ 1 := by
      dsimp only [w]
      rw [norm_smul, Real.norm_eq_abs, he, mul_one]
      apply abs_le.mpr
      constructor <;> linarith only [(slab i).1, (slab j).1, (slab i).2, (slab j).2]
    have subid : g i - g j = (x i - x j) - w := by
      dsimp only [g, w]
      rw [sub_smul]
      abel
    have plusid : g i - g j + w = x i - x j := by rw [subid]; abel
    have gu := norm_sub_le (x i - x j) w
    have gl := norm_add_le (g i - g j) w
    rw [← subid] at gu
    rw [plusid] at gl
    rw [dist_eq_norm (x i) (x j)] at xl xu
    simp only [dist_eq_norm (g i) (g j)]
    have hD₀ : 0 ≤ D := by linarith
    constructor
    · nlinarith only [xl, mesh i j hij, mul_le_mul_of_nonneg_left gl hD₀,
        mul_le_mul_of_nonneg_left ew hD₀]
    · nlinarith only [gu, ew, xu, mesh i j hij, hD]
```
