```lean
abbrev wtLabels (n m : ℕ) := Fin n → Fin m × Bool

def wtReadBit {m : ℕ} (p : Fin m × Bool) (z : Cube m) : Bool :=
  if p.2 then z p.1 else !(z p.1)

def wtRead {n m : ℕ} (r : wtLabels n m) (z : Cube m) : Cube n :=
  fun i => wtReadBit (r i) z

theorem wtOneSlot {m : ℕ} (z : Cube m) (j : Fin m) (x y : Bool) :
    (∑ p : Fin m × Bool,
      if wtReadBit p z = x ∧ wtReadBit p (flipAt j z) = y then (1 : ℝ) else 0) =
      if x = y then (m : ℝ)-1 else 1 := by
  classical
  have slot (a : Fin m) :
      (∑ s : Bool, if wtReadBit (a,s) z = x ∧ wtReadBit (a,s) (flipAt j z) = y
        then (1 : ℝ) else 0) =
      if a = j then (if x = y then 0 else 1) else (if x = y then 1 else 0) := by
    by_cases h : a = j
    · subst a
      cases x <;> cases y <;> cases h : z j <;> simp [wtReadBit, flipAt, h]
    · cases x <;> cases y <;> cases hz : z a <;> simp [wtReadBit, flipAt, h, hz]
  rw [Fintype.sum_prod_type]
  simp_rw [slot]
  by_cases h : x = y
  · simp only [if_pos h]
    have comp (a : Fin m) : (if a = j then (0 : ℝ) else 1) =
        1 - (if a = j then 1 else 0) := by split <;> norm_num
    simp_rw [comp]
    simp [Finset.sum_sub_distrib]
  · simp [h]

set_option maxHeartbeats 1500000 in
theorem wtCoordinateProduct {α : Type*} [Fintype α] (n : ℕ) (w : Fin n → α → ℝ) :
    (∑ r : Fin n → α, ∏ i, w i (r i)) = ∏ i, ∑ a, w i a := by
  classical
  first
  | symm; apply Finset.prod_univ_sum <;> rfl
  | symm; apply Fintype.prod_sum <;> rfl
  | induction n with
    | zero => simp
    | succ n ih =>
      let E : (α × (Fin n → α)) ≃ (Fin (n+1) → α) :=
        { toFun := fun p => Fin.cons p.1 p.2
          invFun := fun r => (r 0, fun i => r i.succ)
          left_inv := by rintro ⟨a,r⟩; simp
          right_inv := by
            intro r
            funext i
            refine Fin.cases ?_ (fun j => ?_) i <;> simp }
      let B (r : Fin (n+1) → α) : ℝ := ∏ i, w i (r i)
      calc
        _ = ∑ p : α × (Fin n → α), B (E p) := (E.sum_comp B).symm
        _ = ∑ a : α, ∑ r : Fin n → α, B (E (a,r)) := Fintype.sum_prod_type _
        _ = ∑ a : α, ∑ r : Fin n → α, w 0 a * ∏ i : Fin n, w i.succ (r i) := by
          apply Finset.sum_congr rfl
          intro a _
          apply Finset.sum_congr rfl
          intro r _
          change (∏ i : Fin (n+1), w i (Fin.cons a r i)) = _
          rw [Fin.prod_univ_succ]
          simp
        _ = _ := by
          simp_rw [← Finset.mul_sum, ih (fun i a => w i.succ a)]
          rw [← Finset.sum_mul, Fin.prod_univ_succ]

theorem wtPairCount {n m : ℕ} (z : Cube m) (j : Fin m) (x y : Cube n) :
    (∑ r : wtLabels n m, if wtRead r z = x ∧ wtRead r (flipAt j z) = y
      then (1 : ℝ) else 0) =
      ∏ i : Fin n, if x i = y i then (m : ℝ)-1 else 1 := by
  classical
  let w (i : Fin n) (p : Fin m × Bool) : ℝ :=
    if wtReadBit p z = x i ∧ wtReadBit p (flipAt j z) = y i then 1 else 0
  have joint (r : wtLabels n m) :
      (if wtRead r z = x ∧ wtRead r (flipAt j z) = y then (1 : ℝ) else 0) =
      ∏ i : Fin n, w i (r i) := by
    have equiv : (∀ i ∈ (Finset.univ : Finset (Fin n)),
        wtReadBit (r i) z = x i ∧ wtReadBit (r i) (flipAt j z) = y i) ↔
        wtRead r z = x ∧ wtRead r (flipAt j z) = y := by
      simp [wtRead, funext_iff, forall_and]
    dsimp only [w]
    rw [Finset.prod_ite_zero]
    by_cases h : wtRead r z = x ∧ wtRead r (flipAt j z) = y
    · rw [if_pos h, if_pos (equiv.mpr h)] <;> simp
    · rw [if_neg h, if_neg (fun ha => h (equiv.mp ha))]
  calc
    _ = ∑ r : Fin n → Fin m × Bool, ∏ i : Fin n, w i (r i) :=
      Finset.sum_congr rfl fun r _ => joint r
    _ = ∏ i : Fin n, ∑ p, w i p := wtCoordinateProduct n w
    _ = _ := Finset.prod_congr rfl fun i _ => wtOneSlot z j (x i) (y i)

noncomputable def wtBucketWeight {n : ℕ} (m : ℕ) (x y : Cube n) : ℝ :=
  ∏ i : Fin n, if x i = y i then (m : ℝ)-1 else 1

theorem wtBucketLaw {n m : ℕ} (z : Cube m) (j : Fin m) (H : Cube n → Cube n → ℝ) :
    (∑ r : wtLabels n m, H (wtRead r z) (wtRead r (flipAt j z))) =
      ∑ x : Cube n, ∑ y : Cube n, wtBucketWeight m x y * H x y := by
  classical
  have expand (a b : Cube n) : H a b = ∑ x : Cube n, ∑ y : Cube n,
      (if a = x ∧ b = y then (1 : ℝ) else 0) * H x y := by
    calc
      H a b = ∑ x : Cube n, ∑ y : Cube n,
          if a = x then (if b = y then H x y else 0) else 0 := by
        simp [Finset.sum_ite_irrel]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro y _
        by_cases hx : a = x <;> by_cases hy : b = y <;> simp [hx,hy]
  calc
    _ = ∑ r : wtLabels n m, ∑ x : Cube n, ∑ y : Cube n,
        (if wtRead r z = x ∧ wtRead r (flipAt j z) = y then (1 : ℝ) else 0) *
        H x y := Finset.sum_congr rfl fun r _ => expand _ _
    _ = ∑ x : Cube n, ∑ y : Cube n, ∑ r : wtLabels n m,
        (if wtRead r z = x ∧ wtRead r (flipAt j z) = y then (1 : ℝ) else 0) *
        H x y := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
    _ = _ := by simp_rw [← Finset.sum_mul, wtPairCount]; rfl

theorem wtBucketInfluence {n m : ℕ} (f : Cube n → ℝ) :
    (∑ r : wtLabels n m, averageSensitivity (fun z => f (wtRead r z))) =
      (m : ℝ) * ∑ x : Cube n, ∑ y : Cube n,
        wtBucketWeight m x y * (if f x ≠ f y then 1 else 0) := by
  classical
  let H : Cube n → Cube n → ℝ := fun x y => if f x ≠ f y then 1 else 0
  have edge (r : wtLabels n m) (j : Fin m) :
      ((sensitiveVertices (fun z => f (wtRead r z)) j).card : ℝ) =
        ∑ z : Cube m, H (wtRead r z) (wtRead r (flipAt j z)) := by
    dsimp only [H]
    rw [← Finset.sum_filter]
    simp [sensitiveVertices]
  let T := ∑ x : Cube n, ∑ y : Cube n, wtBucketWeight m x y * H x y
  change _ = (m : ℝ) * T
  unfold averageSensitivity
  simp_rw [edge, ← Finset.sum_div]
  rw [Finset.sum_comm]
  have coordinate (j : Fin m) :
      (∑ r : wtLabels n m, ∑ z : Cube m, H (wtRead r z) (wtRead r (flipAt j z))) =
        (2 : ℝ)^m * T := by
    rw [Finset.sum_comm]
    simp_rw [wtBucketLaw]
    simp [T, Cube, Fintype.card_pi]
  simp_rw [coordinate]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hp : (2 : ℝ)^m ≠ 0 := by positivity
  field_simp [hp] <;> ring

theorem wtAnnealedCascade (ρ e o : ℝ) (J : ℕ → ℝ)
    (hρ : 0 < ρ) (he : 0 ≤ e) (ho : 0 ≤ o)
    (hcorr : e + 2*o ≤ ρ) (hz : 0 ≤ 1 - ρ - e)
    (h0 : J 0 = 0)
    (hs : ∀ l, J (l+1) = e + o + (1-ρ-e) * J l)
    (L : ℕ) (hL : 1 ≤ (L : ℝ) * ρ) :
    J L = (e+o) * (1-(1-ρ-e)^L) / (ρ+e) ∧
      (1-Real.exp (-1)) * ((e+2*o)/2) ≤ ρ * J L := by
  have hd : 0 < ρ + e := by linarith
  have formula (m : ℕ) : J m = (e+o) * (1-(1-ρ-e)^m) / (ρ+e) := by
    induction m with
    | zero => simp [h0]
    | succ m ih =>
      rw [hs, ih, pow_succ]
      field_simp [hd.ne'] <;> ring
  refine ⟨formula L, ?_⟩
  have hbase : 1-ρ-e ≤ Real.exp (-(ρ+e)) := by
    linarith only [Real.add_one_le_exp (-(ρ+e))]
  have hpow := pow_le_pow_left₀ hz hbase L
  rw [← Real.exp_nat_mul] at hpow
  have hexp : Real.exp ((L : ℝ) * -(ρ+e)) ≤ Real.exp (-1) := by
    apply Real.exp_le_exp.mpr
    nlinarith only [hL, mul_nonneg (Nat.cast_nonneg L : (0:ℝ) ≤ L) he]
  have hprob : 1 - Real.exp (-1) ≤ 1-(1-ρ-e)^L := by linarith only [hpow, hexp]
  have hfactor : ((e+2*o)/2) * (ρ+e) ≤ ρ * (e+o) := by
    nlinarith only [mul_nonneg he (sub_nonneg.mpr hcorr)]
  have hnon : 0 ≤ 1 - Real.exp (-1) := by
    have := Real.exp_le_exp.mpr (show (-1:ℝ) ≤ 0 by norm_num)
    simpa using sub_nonneg.mpr this
  rw [formula, ← mul_div_assoc, le_div_iff₀ hd]
  nlinarith only [mul_le_mul_of_nonneg_left hfactor hnon,
    mul_le_mul_of_nonneg_left hprob (mul_nonneg hρ.le (add_nonneg he ho))]

noncomputable def wtChar {n : ℕ} (S : Finset (Fin n)) (x : Cube n) : ℝ :=
  ∏ i ∈ S, cubeCoord x i

noncomputable def wtCoeff {n : ℕ} (g : Cube n → ℝ) (S : Finset (Fin n)) : ℝ :=
  (∑ x : Cube n, g x * wtChar S x) / (2 : ℝ)^n

noncomputable def wtTail {n : ℕ} (g : Cube n → ℝ) (k : ℕ) : ℝ :=
  ∑ S : Finset (Fin n), if k ≤ S.card then (wtCoeff g S)^2 else 0

noncomputable def wtStability {n : ℕ} (g : Cube n → ℝ) (r : ℝ) : ℝ :=
  (∑ x : Cube n, ∑ y : Cube n, g x * g y *
    ∏ i : Fin n, (1 + r * cubeCoord x i * cubeCoord y i)) / ((2 : ℝ)^n)^2

theorem wtSpectrum {n : ℕ} (g : Cube n → ℝ) (r : ℝ) :
    wtStability g r = ∑ S : Finset (Fin n), r^S.card * (wtCoeff g S)^2 := by
  classical
  have ker (x y : Cube n) :
      (∏ i : Fin n, (1 + r * cubeCoord x i * cubeCoord y i)) =
      ∑ S : Finset (Fin n), r^S.card * wtChar S x * wtChar S y := by
    rw [Finset.prod_one_add,
      show (Finset.univ : Finset (Fin n)).powerset = Finset.univ by ext s; simp]
    apply Finset.sum_congr rfl
    intro S _
    simp [wtChar, Finset.prod_mul_distrib]
  have fact (S : Finset (Fin n)) :
      (∑ x : Cube n, ∑ y : Cube n, g x * g y *
        (r^S.card * wtChar S x * wtChar S y)) =
      r^S.card * (∑ x : Cube n, g x * wtChar S x)^2 := by
    calc
      _ = ∑ x : Cube n, ∑ y : Cube n,
          (r^S.card * (g x * wtChar S x)) * (g y * wtChar S y) := by
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro y _
        ring
      _ = _ := by simp only [← Finset.mul_sum, ← Finset.sum_mul, sq]; ring
  calc
    _ = (∑ x : Cube n, ∑ S : Finset (Fin n), ∑ y : Cube n, g x * g y *
        (r^S.card * wtChar S x * wtChar S y)) / ((2 : ℝ)^n)^2 := by
      unfold wtStability
      simp_rw [ker, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
    _ = (∑ S : Finset (Fin n), ∑ x : Cube n, ∑ y : Cube n, g x * g y *
        (r^S.card * wtChar S x * wtChar S y)) / ((2 : ℝ)^n)^2 := by
      rw [Finset.sum_comm]
    _ = _ := by
      simp_rw [fact]
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro S _
      rw [wtCoeff, div_pow]
      ring

theorem wtStability_nonneg {n : ℕ} (g : Cube n → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ wtStability g r := by
  rw [wtSpectrum]
  exact Finset.sum_nonneg fun S _ => mul_nonneg (pow_nonneg hr _) (sq_nonneg _)

theorem wtStability_one {n : ℕ} (g : Cube n → ℝ) :
    wtStability g 1 = (∑ x : Cube n, (g x)^2) / (2 : ℝ)^n := by
  classical
  have ker (x y : Cube n) :
      (∏ i : Fin n, (1 + (1 : ℝ) * cubeCoord x i * cubeCoord y i)) =
      if x = y then (2 : ℝ)^n else 0 := by
    by_cases h : x = y
    · subst y
      have hh (i : Fin n) :
          1 + (1 : ℝ) * cubeCoord x i * cubeCoord x i = 2 := by
        cases hi : x i <;> norm_num [cubeCoord, hi]
      simp_rw [hh]
      simp
    · rw [if_neg h]
      have hh : ∃ i, x i ≠ y i := by
        by_contra! heq
        exact h (funext heq)
      obtain ⟨i,hi⟩ := hh
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      cases hx : x i <;> cases hy : y i <;> simp_all [cubeCoord]
  have diagonal (x : Cube n) :
      (∑ y : Cube n, g x * g y *
        ∏ i : Fin n, (1 + (1 : ℝ) * cubeCoord x i * cubeCoord y i)) =
      (g x)^2 * (2 : ℝ)^n := by
    simp_rw [ker]
    simp [mul_ite, sq]
  unfold wtStability
  simp_rw [diagonal]
  rw [← Finset.sum_mul]
  have hn : (2 : ℝ)^n ≠ 0 := by positivity
  field_simp <;> ring

theorem wtTail_noise {n : ℕ} (g : Cube n → ℝ) {k : ℕ} (hk : 0 < k) :
    (1 - Real.exp (-1)) * wtTail g k ≤
      wtStability g 1 - wtStability g (1 - 1/(k : ℝ)) := by
  classical
  let r : ℝ := 1 - 1/(k : ℝ)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hkp : (0 : ℝ) < k := by linarith
  have hr0 : 0 ≤ r := by
    dsimp [r]
    apply sub_nonneg.mpr
    apply (div_le_iff₀ hkp).mpr
    simpa using hk1
  have hr1 : r ≤ 1 := by
    dsimp [r]
    linarith only [one_div_pos.mpr hkp]
  have hrk : r^k ≤ Real.exp (-1) := by
    have h : r ≤ Real.exp (-(1/(k : ℝ))) := by
      dsimp [r]
      linarith only [Real.add_one_le_exp (-(1/(k : ℝ)))]
    have hp := pow_le_pow_left₀ hr0 h k
    rw [← Real.exp_nat_mul] at hp
    convert hp using 2 <;> field_simp
  change _ ≤ wtStability g 1 - wtStability g r
  rw [wtSpectrum, wtSpectrum, ← Finset.sum_sub_distrib, wtTail, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro S _
  by_cases h : k ≤ S.card
  · have hs : r^S.card ≤ r^k := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h
      rw [hm, pow_add]
      apply mul_le_of_le_one_right (pow_nonneg hr0 k)
      apply pow_le_one₀ <;> assumption
    simp only [if_pos h, one_pow, one_mul]
    nlinarith only [mul_nonneg (sub_nonneg.mpr (hs.trans hrk)) (sq_nonneg (wtCoeff g S))]
  · have hs : r^S.card ≤ 1 := by apply pow_le_one₀ <;> assumption
    simp only [if_neg h, mul_zero, one_pow, one_mul]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hs) (sq_nonneg (wtCoeff g S))]
```
