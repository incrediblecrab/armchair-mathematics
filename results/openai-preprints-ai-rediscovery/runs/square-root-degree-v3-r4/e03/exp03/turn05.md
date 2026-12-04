```lean
private theorem graph15_shell_bound {u h₁ h₂ h₃ h₄ h₅ K : ℤ}
    (hu : -1 ≤ u) (b₂ : h₂ ≤ 105) (b₄ : h₄ ≤ 1365) (b₅ : h₅ ≤ 3003)
    (eK : K = -45*u + 17*h₁ - 5*h₂ + h₃)
    (e₄ : h₄ = -210*u + 84*h₁ - 28*h₂ + 7*h₃)
    (e₅ : h₅ = -924*u + 350*h₁ - 105*h₂ + 20*h₃) :
    K ≤ 168 ∧ (2 ∣ K → 5 ∣ h₁ → 5 ∣ h₂ → 5 ∣ h₃ → K ≤ 160) := by
  have he : 154*K = 7*h₅ + 2*h₄ - 42*u + 21*h₂ := by
    rw [eK, e₄, e₅]
    ring
  omega

private def g15Supp {ι : Type*} [Fintype ι] (x : Cube ι) : Finset ι :=
  Finset.univ.filter (fun i => x i = true)

private def g15Equiv (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Cube ι ≃ Finset ι where
  toFun := g15Supp
  invFun := fun s i => decide (i ∈ s)
  left_inv x := by
    funext i
    cases h : x i <;> simp [g15Supp, h]
  right_inv s := by ext i; simp [g15Supp]

private def g15Char {ι : Type*} (s : Finset ι) (x : Cube ι) : ℤ :=
  ∏ i ∈ s, if x i then (-1 : ℤ) else 1

private theorem g15Char_cast {ι : Type*} (s : Finset ι) (x : Cube ι) :
    (g15Char s x : ℝ) = character s x := by
  simp only [g15Char, character, Int.cast_prod]
  apply Finset.prod_congr rfl
  intro i _
  cases h : x i <;> simp [sign]

private theorem g15split {ι : Type*} [DecidableEq ι] (s t : Finset ι)
    (f : Finset ι → ℤ) (hd : Disjoint s t) :
    ∑ a ∈ (s ∪ t).powerset, f a =
      ∑ a ∈ s.powerset, ∑ b ∈ t.powerset, f (a ∪ b) := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp
  | @insert i s hi ih =>
    have hd' : Disjoint s t := hd.mono_left (Finset.subset_insert _ _)
    have hit : i ∉ t := Finset.disjoint_left.mp hd (Finset.mem_insert_self _ _)
    have hi' : i ∉ s ∪ t := fun h => (Finset.mem_union.mp h).elim hi hit
    simp only [Finset.insert_union, Finset.sum_powerset_insert hi',
      Finset.sum_powerset_insert hi]
    rw [ih (f := f) hd', ih (f := fun a => f (insert i a)) hd']

private def g15Rad (c : ℕ → ℤ) (p m : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (p+1), p.choose j •
    ∑ k ∈ Finset.range (m+1), m.choose k • (c (j+k) * (-1)^k)

private theorem g15Rad_eval {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : Cube ι) (c : ℕ → ℤ) :
    ∑ s : Finset ι, c s.card * g15Char s x =
      g15Rad c (Fintype.card ι - (g15Supp x).card) (g15Supp x).card := by
  let m := g15Supp x
  let p := Finset.univ \ m
  have hd : Disjoint p m := Finset.disjoint_left.mpr fun _ hp hm =>
    (Finset.mem_sdiff.mp hp).2 hm
  have hall : p ∪ m = Finset.univ := by
    ext i
    by_cases h : i ∈ m <;> simp [p, h]
  have hpCard : p.card = Fintype.card ι - m.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ m), Finset.card_univ]
  have entry (a b : Finset ι) (ha : a ∈ p.powerset) (hb : b ∈ m.powerset) :
      c (a ∪ b).card * g15Char (a ∪ b) x =
        c (a.card + b.card) * (-1)^b.card := by
    have ha' := Finset.mem_powerset.mp ha
    have hb' := Finset.mem_powerset.mp hb
    have hab : Disjoint a b := hd.mono ha' hb'
    have h₁ : g15Char a x = 1 := by
      apply Finset.prod_eq_one
      intro i hi
      have hn := (Finset.mem_sdiff.mp (ha' hi)).2
      cases h : x i with
      | false => simp
      | true => exact (hn (by simp [m, g15Supp, h])).elim
    have h₂ : g15Char b x = (-1 : ℤ)^b.card := by
      unfold g15Char
      calc
        _ = ∏ _i ∈ b, (-1 : ℤ) := by
          apply Finset.prod_congr rfl
          intro i hi
          have hx : x i = true := (Finset.mem_filter.mp (hb' hi)).2
          simp [hx]
        _ = _ := by simp
    have h₃ : g15Char (a ∪ b) x = g15Char a x * g15Char b x :=
      Finset.prod_union hab
    rw [Finset.card_union_of_disjoint hab, h₃, h₁, h₂, one_mul]
  let inner (j : ℕ) : ℤ :=
    ∑ k ∈ Finset.range (m.card+1), m.card.choose k • (c (j+k) * (-1)^k)
  calc
    _ = ∑ s ∈ (p ∪ m).powerset, c s.card * g15Char s x := by
      rw [hall, Finset.powerset_univ]
    _ = ∑ a ∈ p.powerset, ∑ b ∈ m.powerset, c (a.card+b.card) * (-1)^b.card := by
      rw [g15split p m _ hd]
      exact Finset.sum_congr rfl fun a ha =>
        Finset.sum_congr rfl fun b hb => entry a b ha hb
    _ = ∑ a ∈ p.powerset, inner a.card := by
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_powerset_apply_card
        (fun k => c (a.card+k) * (-1 : ℤ)^k) (x := m)
    _ = g15Rad c p.card m.card := Finset.sum_powerset_apply_card inner
    _ = _ := by rw [hpCard]

private def g15C : ℕ → ℤ
  | 1 => 77
  | 9 => -3
  | 11 => 6
  | 13 => 4
  | 15 => -126
  | _ => 0

private def g15Q : ℕ → ℤ
  | 0 => -42
  | 2 => 21
  | 4 => 2
  | 5 => 7
  | 10 => -7
  | 11 => -2
  | 13 => -21
  | 15 => 42
  | _ => 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem g15tab : ∀ w : Fin 16,
    g15Rad g15C (15-w.val) w.val = 128 * g15Q w.val := by decide +kernel

private theorem g15abs :
    ∑ x : Cube (Fin 15), |g15Q (g15Supp x).card| = 51996 := by
  calc
    _ = ∑ s : Finset (Fin 15), |g15Q s.card| :=
      (g15Equiv (Fin 15)).sum_comp (fun s => |g15Q s.card|)
    _ = ∑ k ∈ Finset.range 16, (15 : ℕ).choose k • |g15Q k| := by
      simpa only [Finset.powerset_univ, Finset.card_univ, Fintype.card_fin] using
        (Finset.sum_powerset_apply_card (fun k => |g15Q k|)
          (x := (Finset.univ : Finset (Fin 15))))
    _ = _ := by decide +kernel

private theorem g15point (x : Cube (Fin 15)) :
    ∑ s : Finset (Fin 15), (g15C s.card : ℝ) * character s x =
      128 * (g15Q (g15Supp x).card : ℝ) := by
  have hw := Finset.card_le_univ (g15Supp x)
  rw [Fintype.card_fin] at hw
  have hh := g15Rad_eval x g15C
  rw [Fintype.card_fin] at hh
  have hz := hh.trans (g15tab ⟨(g15Supp x).card, Nat.lt_succ_of_le hw⟩)
  simpa only [Int.cast_sum, Int.cast_mul, Int.cast_ofNat, g15Char_cast] using
    congrArg (fun z : ℤ => (z : ℝ)) hz

private theorem g15score (f : Cube (Fin 15) → ℝ) (hd : fourierDegree f ≤ 7) :
    ∑ s : Finset (Fin 15), (g15C s.card : ℝ) * fourierCoeff f s =
      77 * singletonSum f := by
  classical
  have low : ∀ i : Fin 8, i.val ≠ 1 → g15C i.val = 0 := by decide
  have hc (s : Finset (Fin 15)) :
      (g15C s.card : ℝ) * fourierCoeff f s =
        if s.card = 1 then 77 * fourierCoeff f s else 0 := by
    by_cases h : s.card = 1
    · simp [h, g15C]
    rw [if_neg h]
    by_cases k : s.card ≤ 7
    · simp [low ⟨s.card, by omega⟩ h]
    · have hz : fourierCoeff f s = 0 := by
        by_contra hn
        have hm : s ∈ (Finset.univ.filter fun t : Finset (Fin 15) => fourierCoeff f t ≠ 0) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩
        have hl : s.card ≤ fourierDegree f := Finset.le_sup (f := Finset.card) hm
        omega
      simp [hz]
  simp_rw [hc]
  rw [← Finset.sum_filter, singletonSum, Finset.mul_sum]
  symm
  apply Finset.sum_bij (fun i _ => ({i} : Finset (Fin 15)))
  · simp
  · simp
  · intro s hs
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hs).2
    exact ⟨i, Finset.mem_univ _, hi.symm⟩
  · simp

private theorem g15changeAvg {α : Type*} {i : Fintype α} (j : Fintype α) (g : α → ℝ) :
    @average α i g = (@Fintype.card α j : ℝ)⁻¹ * (@Finset.univ α j).sum g := by
  cases Subsingleton.elim i j
  rfl

private theorem g15raw (f : Cube (Fin 15) → ℝ) (s : Finset (Fin 15)) :
    fourierCoeff f s = (32768 : ℝ)⁻¹ * ∑ x, f x * character s x := by
  have hc : (Fintype.card (Cube (Fin 15)) : ℝ) = 32768 := by
    norm_num [Cube, Fintype.card_pi]
  calc
    _ = (Fintype.card (Cube (Fin 15)) : ℝ)⁻¹ * ∑ x, f x * character s x := by
      unfold fourierCoeff
      exact g15changeAvg _ _
    _ = _ := congrArg (fun z : ℝ => z⁻¹ * ∑ x, f x * character s x) hc

private theorem g15arith {a t : ℝ}
    (he : 77 * a = (32768 : ℝ)⁻¹ * t) (hb : t ≤ 128 * 51996) :
    a ≤ 12999 / 4928 := by
  linarith

theorem fifteen_cube_septics_bound (f : Cube (Fin 15) → ℝ)
    (hf : IsBoolean f) (hd : fourierDegree f ≤ 7) :
    singletonSum f ≤ 12999 / 4928 := by
  have he : 77 * singletonSum f =
      (32768 : ℝ)⁻¹ * ∑ x, f x * (128 * (g15Q (g15Supp x).card : ℝ)) := by
    rw [← g15score f hd]
    simp_rw [g15raw, ← g15point, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro s _
    ring
  have bound (x : Cube (Fin 15)) :
      f x * (128 * (g15Q (g15Supp x).card : ℝ)) ≤
        128 * (|g15Q (g15Supp x).card| : ℤ) := by
    rw [Int.cast_abs]
    rcases hf x with h | h
    · rw [h]
      linarith [neg_abs_le (g15Q (g15Supp x).card : ℝ)]
    · rw [h]
      linarith [le_abs_self (g15Q (g15Supp x).card : ℝ)]
  have hb := Finset.sum_le_sum (s := Finset.univ) (fun x _ => bound x)
  rw [← Finset.mul_sum, ← Int.cast_sum, g15abs] at hb
  exact g15arith he (by simpa only [Int.cast_ofNat] using hb)

theorem fifteen_cube_septics_no_seed (f : Cube (Fin 15) → ℝ)
    (hf : IsBoolean f) (hd : fourierDegree f ≤ 7) :
    singletonSum f < Real.sqrt 7 := by
  have hn : (12999 : ℝ) / 4928 < Real.sqrt 7 := by
    by_contra! h
    have hh := mul_self_le_mul_self (Real.sqrt_nonneg (7 : ℝ)) h
    nlinarith only [hh, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7)]
  exact lt_of_le_of_lt (fifteen_cube_septics_bound f hf hd) hn
```
