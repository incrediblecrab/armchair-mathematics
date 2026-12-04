```lean
set_option maxHeartbeats 3000000 in
theorem polynomialThreshold_exact_ternary_extraction {n : ℕ}
    (p : MvPolynomial (Fin n) ℝ) :
    let u := polynomialValue p
    let s := fun t : ℝ => if t = 0 then 0 else thresholdSign t
    ∃ q : MvPolynomial (Fin n) ℝ, q.support ⊆ p.support ∧
      (∑ i : Fin n,
        (∑ x : Cube n, |s (u x) - s (u (flipAt i x))| / 2) /
        (∑ x : Cube n, if u x = 0 ∧ u (flipAt i x) = 0 then (0 : ℝ) else 1))
        ≤ averageSensitivity (polynomialThreshold q) := by
  classical
  let u := polynomialValue p
  let sg := fun t : ℝ => if t = 0 then 0 else thresholdSign t
  let cost (i : Fin n) (x : Cube n) := |sg (u x) - sg (u (flipAt i x))| / 2
  let hit (i : Fin n) (x : Cube n) : ℝ :=
    if u x = 0 ∧ u (flipAt i x) = 0 then 0 else 1
  let W (i : Fin n) := (∑ x : Cube n, hit i x)⁻¹
  let tr (x : Cube n) : Cube n ≃ Cube n :=
    { toFun := fun y j => Bool.xor (x j) (y j)
      invFun := fun y j => Bool.xor (x j) (y j)
      left_inv := by
        intro y
        funext j
        change Bool.xor (x j) (Bool.xor (x j) (y j)) = y j
        cases x j <;> cases y j <;> rfl
      right_inv := by
        intro y
        funext j
        change Bool.xor (x j) (Bool.xor (x j) (y j)) = y j
        cases x j <;> cases y j <;> rfl }
  have tr_flip (i : Fin n) (x y : Cube n) :
      tr (flipAt i x) y = flipAt i (tr x y) := by
    funext j
    by_cases hj : j = i
    · subst j
      change Bool.xor (Function.update x i (!(x i)) i) (y i) =
        Function.update (tr x y) i (!(tr x y i)) i
      simp only [Function.update_self]
      change Bool.xor (!(x i)) (y i) = !(Bool.xor (x i) (y i))
      cases x i <;> cases y i <;> rfl
    · simp [tr, flipAt, hj]
  let L := fun t : ℝ => decide (0 ≤ t)
  let H (a : Cube n → ℝ) (x : Cube n) := ∑ y : Cube n, a y * u (tr x y)
  let edge (f : Cube n → Bool) (i : Fin n) (x : Cube n) : ℝ :=
    if f x = f (flipAt i x) then 0 else 1
  let score (f : Cube n → Bool) := ∑ i : Fin n, ∑ x : Cube n, W i * edge f i x
  let R : Finset (Cube n → Bool) := Finset.univ.filter fun f =>
    ∃ a : Cube n → ℝ, ∀ x, f x = L (H a x)
  have hR : R.Nonempty := by
    exact ⟨fun x => L (H (fun _ => 0) x), Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, fun _ => 0, fun _ => rfl⟩⟩
  obtain ⟨f, hf, hmax⟩ := R.exists_max_image score hR
  obtain ⟨a, ha⟩ := (Finset.mem_filter.mp hf).2
  let overlaySign (k : Bool) (y x : Cube n) : Bool :=
    if u (tr x y) = 0 then f x else Bool.xor (L (u (tr x y))) k
  have hmax_overlay (k : Bool) (y : Cube n) : score (overlaySign k y) ≤ score f := by
    apply hmax
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    let v (x : Cube n) := u (tr x y)
    let K := (∑ x : Cube n, |H a x| / |v x|) + 1
    let w : ℝ := if k then -K else K
    let b (z : Cube n) := a z + (if z = y then w else 0)
    have hshift (x : Cube n) : H b x = H a x + w * v x := by
      simp [H, b, v, add_mul, ite_mul, Finset.sum_add_distrib]
    refine ⟨b, fun x => ?_⟩
    rw [hshift]
    change (if v x = 0 then f x else Bool.xor (L (v x)) k) =
      L (H a x + w * v x)
    by_cases hz : v x = 0
    · simp [hz, ha x]
    rw [if_neg hz]
    have hdom : |H a x| < K * |v x| := by
      apply (div_lt_iff₀ (abs_pos.mpr hz)).mp
      have hb : |H a x| / |v x| ≤ ∑ z : Cube n, |H a z| / |v z| :=
        Finset.single_le_sum (f := fun z : Cube n => |H a z| / |v z|)
          (fun z _ => by positivity) (Finset.mem_univ x)
      dsimp only [K]
      linarith only [hb]
    rcases lt_or_gt_of_ne hz with hn | hp
    · rw [abs_of_neg hn] at hdom
      have A : H a x + K * v x < 0 := by
        linarith only [hdom, le_abs_self (H a x)]
      have B : 0 ≤ H a x + -K * v x := by
        linarith only [hdom, neg_abs_le (H a x)]
      cases k
      · change Bool.xor (decide (0 ≤ v x)) false = decide (0 ≤ H a x + K * v x)
        simp [hn.not_ge, A.not_ge]
      · change Bool.xor (decide (0 ≤ v x)) true = decide (0 ≤ H a x + -K * v x)
        simp [hn.not_ge] <;> linarith only [B]
    · rw [abs_of_pos hp] at hdom
      have A : 0 ≤ H a x + K * v x := by
        linarith only [hdom, neg_abs_le (H a x)]
      have B : H a x + -K * v x < 0 := by
        linarith only [hdom, le_abs_self (H a x)]
      cases k
      · change Bool.xor (decide (0 ≤ v x)) false = decide (0 ≤ H a x + K * v x)
        simp [hp.le, A]
      · change Bool.xor (decide (0 ≤ v x)) true = decide (0 ≤ H a x + -K * v x)
        simp [hp.le] <;> linarith only [B]
  have splitVal (t : ℝ) :
      (t = 0 ∧ 0 ≤ t) ∨ (t ≠ 0 ∧ 0 ≤ t) ∨ (t ≠ 0 ∧ ¬ 0 ≤ t) := by
    by_cases hz : t = 0
    · exact Or.inl ⟨hz, hz.symm.le⟩
    · by_cases hp : 0 ≤ t
      · exact Or.inr (Or.inl ⟨hz, hp⟩)
      · exact Or.inr (Or.inr ⟨hz, hp⟩)
  have gain (i : Fin n) (x y : Cube n) :
      cost i (tr x y) - hit i (tr x y) * edge f i x =
        (edge (overlaySign false y) i x + edge (overlaySign true y) i x) * (2 : ℝ)⁻¹ -
        edge f i x := by
    simp only [cost, sg, hit, edge, overlaySign, L, thresholdSign, tr_flip]
    rcases splitVal (u (tr x y)) with ⟨hz,hp⟩ | ⟨hz,hp⟩ | ⟨hz,hp⟩ <;>
      rcases splitVal (u (flipAt i (tr x y))) with ⟨hw,hq⟩ | ⟨hw,hq⟩ | ⟨hw,hq⟩ <;>
      cases f x <;> cases f (flipAt i x) <;> norm_num [hz, hp, hw, hq, Bool.xor]
  have no_gain (y : Cube n) : (∑ i : Fin n, ∑ x : Cube n,
      W i * (cost i (tr x y) - hit i (tr x y) * edge f i x)) ≤ 0 := by
    calc
      _ = (score (overlaySign false y) + score (overlaySign true y)) * (2 : ℝ)⁻¹ -
          score f := by
        simp_rw [gain]
        simp only [score, mul_sub, ← mul_assoc, mul_add, Finset.sum_sub_distrib,
          Finset.sum_add_distrib, ← Finset.sum_mul]
      _ ≤ 0 := by linarith only [hmax_overlay false y, hmax_overlay true y]
  have inner (i : Fin n) (x : Cube n) :
      (∑ y : Cube n, W i * (cost i (tr x y) - hit i (tr x y) * edge f i x)) =
        W i * ((∑ z : Cube n, cost i z) - (∑ z : Cube n, hit i z) * edge f i x) := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul,
      (tr x).sum_comp (cost i), (tr x).sum_comp (hit i)]
  have reorder (F : Cube n → Fin n → Cube n → ℝ) :
      (∑ y, ∑ i, ∑ x, F y i x) = ∑ i, ∑ x, ∑ y, F y i x := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have total := Finset.sum_nonpos (s := (Finset.univ : Finset (Cube n)))
    (fun y _ => no_gain y)
  rw [reorder] at total
  simp_rw [inner] at total
  simp only [mul_sub, Finset.sum_sub_distrib, sub_nonpos] at total
  have loss (i : Fin n) (x : Cube n) :
      W i * ((∑ z : Cube n, hit i z) * edge f i x) ≤ edge f i x := by
    by_cases h : (∑ z : Cube n, hit i z) = 0
    · have he : 0 ≤ edge f i x := by dsimp only [edge]; split <;> norm_num
      simpa [W, h] using he
    · simp [W, ← mul_assoc, h]
  have hcard : (Fintype.card (Cube n) : ℝ) = (2 : ℝ)^n := by
    exact_mod_cast (show Fintype.card (Cube n) = 2^n by simp [Cube])
  have bound : (∑ i : Fin n, (∑ z : Cube n, cost i z) / (∑ z : Cube n, hit i z)) *
      (2 : ℝ)^n ≤ ∑ i : Fin n, ∑ x : Cube n, edge f i x := by
    calc
      _ = ∑ i : Fin n, ∑ _x : Cube n, W i * (∑ z : Cube n, cost i z) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, W, div_eq_mul_inv]
        ring
      _ ≤ _ := total.trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun x _ => loss i x)
  let phase (y : Cube n) (j : Fin n) : ℝ := if y j then -1 else 1
  let T (y : Cube n) (m : Fin n →₀ ℕ) := m.prod fun j k => (phase y j)^k
  let X (x : Cube n) (m : Fin n →₀ ℕ) := m.prod fun j k => (cubeCoord x j)^k
  have hcoord (x y : Cube n) (j : Fin n) :
      cubeCoord (tr x y) j = cubeCoord x j * phase y j := by
    change (if Bool.xor (x j) (y j) then (1 : ℝ) else -1) =
      (if x j then 1 else -1) * (if y j then -1 else 1)
    cases x j <;> cases y j <;> norm_num [Bool.xor]
  have hX (x y : Cube n) (m : Fin n →₀ ℕ) : X (tr x y) m = X x m * T y m := by
    simp only [X, T, Finsupp.prod, hcoord, mul_pow, Finset.prod_mul_distrib]
  have evalp (x : Cube n) : u x = ∑ m ∈ p.support, p.coeff m * X x m := by
    change MvPolynomial.eval (cubeCoord x) p = _
    conv_lhs => rw [MvPolynomial.as_sum p]
    simp only [map_sum, MvPolynomial.eval_monomial, X]
  let coef (m : Fin n →₀ ℕ) := p.coeff m * ∑ y : Cube n, a y * T y m
  let q : MvPolynomial (Fin n) ℝ := ∑ m ∈ p.support, MvPolynomial.monomial m (coef m)
  have hs : q.support ⊆ p.support := by
    intro m hm
    by_contra hn
    have hzero : q.coeff m = 0 := by
      simp only [q, MvPolynomial.coeff_sum]
      apply Finset.sum_eq_zero
      intro k hk
      have hkm : k ≠ m := fun e => hn (e ▸ hk)
      simp [MvPolynomial.coeff_monomial, hkm, Ne.symm hkm]
    exact (MvPolynomial.mem_support_iff.mp hm) hzero
  have evalq (x : Cube n) : polynomialValue q x = H a x := by
    change MvPolynomial.eval (cubeCoord x)
      (∑ m ∈ p.support, MvPolynomial.monomial m (coef m)) = _
    simp only [map_sum, MvPolynomial.eval_monomial]
    change (∑ m ∈ p.support, coef m * X x m) = ∑ y : Cube n, a y * u (tr x y)
    calc
      _ = ∑ m ∈ p.support, ∑ y : Cube n, a y * (p.coeff m * X (tr x y) m) := by
        apply Finset.sum_congr rfl
        intro m _
        simp only [coef, hX, Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro y _
        ring
      _ = ∑ y : Cube n, ∑ m ∈ p.support, a y * (p.coeff m * X (tr x y) m) := Finset.sum_comm
      _ = _ := by simp_rw [evalp, Finset.mul_sum]
  have edge_card (i : Fin n) :
      (∑ x : Cube n, edge f i x) = ((sensitiveVertices (polynomialThreshold q) i).card : ℝ) := by
    have e (x : Cube n) : edge f i x =
        if polynomialThreshold q x ≠ polynomialThreshold q (flipAt i x) then (1 : ℝ) else 0 := by
      simp only [edge, ha, L, polynomialThreshold, evalq, thresholdSign]
      by_cases h₁ : 0 ≤ H a x <;> by_cases h₂ : 0 ≤ H a (flipAt i x) <;> norm_num [h₁, h₂]
    simp_rw [e]
    rw [← Finset.sum_filter]
    simp [sensitiveVertices]
  refine ⟨q, hs, ?_⟩
  change (∑ i : Fin n, (∑ x : Cube n, cost i x) / (∑ x : Cube n, hit i x)) ≤
    ∑ i : Fin n, ((sensitiveVertices (polynomialThreshold q) i).card : ℝ) / (2 : ℝ)^n
  calc
    _ ≤ (∑ i : Fin n, ∑ x : Cube n, edge f i x) / (2 : ℝ)^n :=
      (le_div_iff₀ (by positivity)).2 bound
    _ = _ := by
      simp_rw [← edge_card, div_eq_mul_inv]
      rw [Finset.sum_mul]
```
