```lean
theorem block_abs_unate_flux_of_coarse
    {n : ℕ} (z : Cube n → ℝ) (hz : Monotone z)
    (F : ℝ → ℝ) (hF : Monotone F)
    (μ δ Q : ℝ) (hδ : 0 < δ) (hQ : 0 ≤ Q)
    (hstep : ∀ t : ℝ, F (t + δ) - F t ≤ Q)
    (hvar : (∑ x : Cube n, (z x - μ)^2) ≤ (2 : ℝ)^n * δ^2) :
    (∑ i : Fin n, ∑ x : Cube n,
      |F (abs (z x)) - F (abs (z (flipAt i x)))|) / (2 : ℝ)^n ≤
        8 * Q * Real.sqrt (n : ℝ) := by
  classical
  let G (t : ℝ) := if 0 ≤ t then F t - F 0 else F 0 - F (-t)
  have gabs (t : ℝ) : |G t| = F (abs t) - F 0 := by
    by_cases ht : 0 ≤ t
    · simp only [G, if_pos ht, abs_of_nonneg ht, abs_of_nonneg (sub_nonneg.mpr (hF ht))]
    · have h := hF (show 0 ≤ -t by linarith)
      simp only [G, if_neg ht, abs_of_neg (lt_of_not_ge ht),
        abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
  have gm : Monotone G := by
    intro u v huv
    by_cases hu : 0 ≤ u
    · simp only [G, if_pos hu, if_pos (hu.trans huv)]
      linarith [hF huv]
    · by_cases hv : 0 ≤ v
      · simp only [G, if_neg hu, if_pos hv]
        linarith [hF hv, hF (show 0 ≤ -u by linarith)]
      · simp only [G, if_neg hu, if_neg hv]
        linarith [hF (neg_le_neg huv)]
  have gs (u : ℝ) : G (u + δ) - G u ≤ 2 * Q := by
    by_cases hu : 0 ≤ u
    · simp only [G, if_pos hu, if_pos (show 0 ≤ u + δ by linarith)]
      linarith [hstep u]
    · by_cases hv : 0 ≤ u + δ
      · simp only [G, if_pos hv, if_neg hu]
        have h₀ := hstep 0
        rw [zero_add] at h₀
        linarith [hF (show u + δ ≤ δ by linarith), hF (show -u ≤ δ by linarith)]
      · simp only [G, if_neg hu, if_neg hv]
        have h := hstep (-(u + δ))
        rw [show -(u + δ) + δ = -u by ring] at h
        linarith
  have steps (u : ℝ) (m : ℕ) :
      G (u + (m : ℝ) * δ) - G u ≤ (m : ℝ) * (2 * Q) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ, show u + ((m : ℝ) + 1) * δ = (u + m * δ) + δ by ring]
      linarith only [ih, gs (u + m * δ)]
  have forward {u v : ℝ} (h : u ≤ v) :
      G v - G u ≤ 2 * Q * (1 + (v-u)/δ) := by
    let m := ⌊(v-u)/δ⌋₊
    have hlo : (m : ℝ) ≤ (v-u)/δ :=
      Nat.floor_le (div_nonneg (sub_nonneg.mpr h) hδ.le)
    have hhi : (v-u)/δ < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    have hv : v ≤ u + ((m : ℝ) + 1) * δ := by
      linarith only [(div_lt_iff₀ hδ).mp hhi]
    have hs := steps u (m+1)
    rw [Nat.cast_succ] at hs
    calc
      G v - G u ≤ G (u + ((m : ℝ) + 1) * δ) - G u := sub_le_sub_right (gm hv) _
      _ ≤ ((m : ℝ) + 1) * (2 * Q) := hs
      _ = 2 * Q * (1 + (m : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (le_refl (1 : ℝ)) hlo) (by positivity)
  have modulus (u v : ℝ) :
      |G u - G v| ≤ 2 * Q * (1 + |(u-v)/δ|) := by
    rcases le_total u v with h | h
    · simpa only [abs_div, abs_of_pos hδ, abs_of_nonpos (sub_nonpos.mpr h),
        abs_of_nonpos (sub_nonpos.mpr (gm h)), neg_sub] using forward h
    · simpa only [abs_div, abs_of_pos hδ, abs_of_nonneg (sub_nonneg.mpr h),
        abs_of_nonneg (sub_nonneg.mpr (gm h))] using forward h
  let N : ℝ := (2 : ℝ)^n
  have hN : 0 < N := by dsimp [N]; positivity
  have hcard : (Fintype.card (Cube n) : ℝ) = N := by simp [Cube, N]
  let D (x : Cube n) := (z x - μ)/δ
  let B (x : Cube n) := G (z x) - G μ
  have hD : (∑ x : Cube n, (D x)^2) ≤ N := by
    simp only [D, div_pow, ← Finset.sum_div]
    exact (div_le_iff₀ (show 0 < δ^2 by positivity)).mpr hvar
  have hB (x : Cube n) : (B x)^2 ≤ 8 * Q^2 * (1 + (D x)^2) := by
    have hb : |B x| ≤ 2 * Q * (1 + |D x|) := modulus (z x) μ
    have hs := pow_le_pow_left₀ (abs_nonneg _) hb 2
    rw [sq_abs] at hs
    calc
      _ ≤ _ := hs
      _ ≤ 8 * Q^2 * (1 + |D x|^2) := by
        nlinarith only [mul_nonneg (sq_nonneg Q) (sq_nonneg (1 - |D x|))]
      _ = _ := by rw [sq_abs]
  have hBsum : (∑ x : Cube n, (B x)^2) ≤ 16 * Q^2 * N := calc
    _ ≤ ∑ x : Cube n, 8 * Q^2 * (1 + (D x)^2) :=
      Finset.sum_le_sum fun x _ => hB x
    _ = 8 * Q^2 * (N + ∑ x : Cube n, (D x)^2) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcard]
    _ ≤ 8 * Q^2 * (N + N) :=
      mul_le_mul_of_nonneg_left (add_le_add (le_refl N) hD) (by positivity)
    _ = _ := by ring
  have bm : Monotone B := fun _ _ h => sub_le_sub_right (gm (hz h)) _
  have orient (i : Fin n) (x : Cube n) :
      |B x - B (flipAt i x)| =
        B x * cubeCoord x i - B (flipAt i x) * cubeCoord x i := by
    cases hx : x i with
    | false =>
      have h : x ≤ flipAt i x := by
        intro j
        by_cases hj : j = i
        · subst j; simp [flipAt, hx]
        · simp [flipAt, hj]
      rw [abs_of_nonpos (sub_nonpos.mpr (bm h))]
      simp [cubeCoord, hx] <;> ring
    | true =>
      have h : flipAt i x ≤ x := by
        intro j
        by_cases hj : j = i
        · subst j; simp [flipAt, hx]
        · simp [flipAt, hj]
      rw [abs_of_nonneg (sub_nonneg.mpr (bm h))]
      simp [cubeCoord, hx]
  have flip_inv (i : Fin n) (x : Cube n) : flipAt i (flipAt i x) = x := by
    funext j
    by_cases hj : j = i
    · subst j; simp [flipAt]
    · simp [flipAt, hj]
  have flip_neg (i : Fin n) (x : Cube n) :
      cubeCoord (flipAt i x) i = -cubeCoord x i := by
    cases hx : x i <;> simp [cubeCoord, flipAt, hx]
  have paired (i : Fin n) :
      (∑ x : Cube n, |B x - B (flipAt i x)|) =
        2 * ∑ x : Cube n, B x * cubeCoord x i := by
    let e : Cube n ≃ Cube n :=
      { toFun := flipAt i, invFun := flipAt i,
        left_inv := flip_inv i, right_inv := flip_inv i }
    have he := e.sum_comp (fun x : Cube n => B x * cubeCoord x i)
    change (∑ x : Cube n, B (flipAt i x) * cubeCoord (flipAt i x) i) =
      (∑ x : Cube n, B x * cubeCoord x i) at he
    simp only [flip_neg, mul_neg, Finset.sum_neg_distrib] at he
    simp_rw [orient]
    rw [Finset.sum_sub_distrib]
    linarith only [he]
  have edge (i : Fin n) (x : Cube n) :
      |F (abs (z x)) - F (abs (z (flipAt i x)))| ≤ |B x - B (flipAt i x)| := by
    let y := flipAt i x
    change |F (abs (z x)) - F (abs (z y))| ≤ |B x - B y|
    calc
      _ = |abs (G (z x)) - abs (G (z y))| := by
        simp only [gabs]; congr 1 <;> ring
      _ ≤ |G (z x) - G (z y)| := by
        have h₁ := abs_add_le (G (z x) - G (z y)) (G (z y))
        have h₂ := abs_add_le (G (z y) - G (z x)) (G (z x))
        rw [sub_add_cancel] at h₁ h₂
        rw [abs_sub_comm (G (z y)) (G (z x))] at h₂
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      _ = _ := by dsimp only [B]; congr 1 <;> ring
  let S (x : Cube n) := ∑ i : Fin n, cubeCoord x i
  have hS : (∑ x : Cube n, (S x)^2) = N * (n : ℝ) := by
    have h : (∑ x : Cube n, (S x)^2) / N = (n : ℝ) := by
      simpa [blockMoment, S, N] using (block_even_moments n).1 (0 : ℝ)
    linarith only [(div_eq_iff hN.ne').mp h]
  let v := ∑ x : Cube n, B x * S x
  have hv : v^2 ≤ (4 * Q * Real.sqrt (n : ℝ) * N)^2 := calc
    _ ≤ (∑ x : Cube n, (B x)^2) * ∑ x : Cube n, (S x)^2 := by
      exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ (16 * Q^2 * N) * (N * (n : ℝ)) := by
      rw [hS]
      exact mul_le_mul_of_nonneg_right hBsum (by positivity)
    _ = _ := by
      simp only [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      ring
  have hvabs : |v| ≤ 4 * Q * Real.sqrt (n : ℝ) * N := by
    simpa only [Real.sqrt_sq_eq_abs,
      abs_of_nonneg (show 0 ≤ 4 * Q * Real.sqrt (n : ℝ) * N by positivity)]
      using Real.sqrt_le_sqrt hv
  apply (div_le_iff₀ hN).mpr
  calc
    _ ≤ ∑ i : Fin n, ∑ x : Cube n, |B x - B (flipAt i x)| :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun x _ => edge i x
    _ = ∑ i : Fin n, 2 * ∑ x : Cube n, B x * cubeCoord x i :=
      Finset.sum_congr rfl fun i _ => paired i
    _ = 2 * v := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp only [v, S, Finset.mul_sum]
    _ ≤ _ := by linarith only [(le_abs_self v).trans hvabs]

noncomputable def blockWeightedSum {b : ℕ} (a : Fin b → ℝ) (x : Cube b) : ℝ :=
  ∑ i, a i * cubeCoord x i

noncomputable def blockWeightedMoment {b : ℕ} (a : Fin b → ℝ) (j : ℕ) (u : ℝ) : ℝ :=
  (∑ x : Cube b, (u + blockWeightedSum a x)^j) / (2 : ℝ)^b

theorem blockWeightedMoment_step {b : ℕ} (a : Fin (b+1) → ℝ) (j : ℕ) (u : ℝ) :
    blockWeightedMoment a j u =
      (blockWeightedMoment (fun i : Fin b => a i.succ) j (u - a 0) +
       blockWeightedMoment (fun i : Fin b => a i.succ) j (u + a 0))/2 := by
  classical
  have shift (s : Bool) (x : Cube b) :
      u + blockWeightedSum a (Fin.cons s x) =
        (if s then u + a 0 else u - a 0) +
          blockWeightedSum (fun i : Fin b => a i.succ) x := by
    simp only [blockWeightedSum, Fin.sum_univ_succ]
    cases s <;> simp [cubeCoord] <;> ring
  unfold blockWeightedMoment
  rw [← (blockSplitCube b).sum_comp
    (fun x : Cube (b+1) => (u + blockWeightedSum a x)^j), Fintype.sum_prod_type]
  change (∑ s : Bool, ∑ x : Cube b,
    (u + blockWeightedSum a (Fin.cons s x))^j) / _ = _
  simp_rw [shift]
  rw [Fintype.sum_bool]
  simp only [Bool.false_eq_true, if_false, if_true, pow_succ]
  field_simp <;> ring

theorem blockWeightedMoment_bounds (b : ℕ) (a : Fin b → ℝ) :
    (∀ u, blockWeightedMoment a 2 u = u^2 + ∑ i, a i^2) ∧
    (∀ u, blockWeightedMoment a 4 u =
      u^4 + 6*(∑ i, a i^2)*u^2 + 3*(∑ i, a i^2)^2 - 2*∑ i, a i^4) ∧
    (∀ u, blockWeightedMoment a 6 u ≤
      u^6 + 15*(∑ i, a i^2)*u^4 + 45*(∑ i, a i^2)^2*u^2 + 15*(∑ i, a i^2)^3) := by
  induction b with
  | zero => simp [blockWeightedMoment, blockWeightedSum]
  | succ b ih =>
    let w := fun i : Fin b => a i.succ
    obtain ⟨h₂,h₄,h₆⟩ := ih w
    have ha : (∑ i, a i^2) = a 0^2 + ∑ i, w i^2 := Fin.sum_univ_succ _
    have hb : (∑ i, a i^4) = a 0^4 + ∑ i, w i^4 := Fin.sum_univ_succ _
    constructor
    · intro u
      rw [blockWeightedMoment_step, ha]
      change (blockWeightedMoment w 2 _ + blockWeightedMoment w 2 _)/2 = _
      rw [h₂, h₂]
      ring
    constructor
    · intro u
      rw [blockWeightedMoment_step, ha, hb]
      change (blockWeightedMoment w 4 _ + blockWeightedMoment w 4 _)/2 = _
      rw [h₄, h₄]
      ring
    · intro u
      rw [blockWeightedMoment_step, ha]
      change (blockWeightedMoment w 6 _ + blockWeightedMoment w 6 _)/2 ≤ _
      have hA : 0 ≤ ∑ i, w i^2 := Finset.sum_nonneg fun i _ => sq_nonneg _
      nlinarith only [h₆ (u-a 0), h₆ (u+a 0),
        mul_nonneg (sq_nonneg u) (show 0 ≤ a 0^4 by positivity),
        mul_nonneg hA (show 0 ≤ a 0^4 by positivity), show 0 ≤ a 0^6 by positivity]

noncomputable def blockTailProb {α : Type*} [Fintype α] (p e : α → ℝ) : ℕ → ℝ → ℝ
  | 0, t => if 0 ≤ t then 1 else 0
  | k+1, t => ∑ x, p x * blockTailProb p e k (t + e x)

theorem blockTailProb_mono {α : Type*} [Fintype α] (p e : α → ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (k : ℕ) : Monotone (blockTailProb p e k) := by
  induction k with
  | zero =>
    intro u v huv
    change (if 0 ≤ u then (1 : ℝ) else 0) ≤ if 0 ≤ v then 1 else 0
    split_ifs <;> linarith
  | succ k ih =>
    intro u v huv
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (ih (add_le_add huv (le_refl (e i)))) (hp0 i)

theorem blockTailProb_quarter {α : Type*} [Fintype α] (p e : α → ℝ)
    (hp : ∑ i, p i = 1) (hp0 : ∀ i, 0 ≤ p i) (he : ∀ i, 0 ≤ e i)
    (h₁ : ∑ i, p i * e i = 1) (h₂ : 2 ≤ ∑ i, p i * (e i)^2)
    (h₃ : ∑ i, p i * (e i)^3 ≤ 15) (k : ℕ) (s : ℝ) :
    blockTailProb p e k (s+1/4) - blockTailProb p e k s ≤
      240 / Real.sqrt ((k : ℝ)+1) := by
  classical
  let T := blockTailProb p e
  have hm (j : ℕ) : Monotone (T j) := blockTailProb_mono p e hp0 j
  obtain ⟨hL,hH⟩ := block_energy_clusters p e hp hp0 he h₁ h₂ h₃
  have step (j : ℕ) (t : ℝ) :
      (T (j+1) t)^2 + ((1/14400 : ℝ)/4) * (T j (t+3/2) - T j (t+5/4))^2 ≤
        ∑ i, p i * (T j (t+e i))^2 := by
    apply block_two_cluster_variance p (fun i => T j (t+e i))
      (fun i => e i ≤ 5/4) (fun i => 3/2 ≤ e i)
      (1/14400) (T j (t+5/4)) (T j (t+3/2)) hp hp0
    · apply hm j
      linarith
    · exact (by norm_num : (1/14400 : ℝ) ≤ 1/5).trans hL
    · exact hH
    · intro i hi
      exact hm j (add_le_add (le_refl t) hi)
    · intro i hi
      exact hm j (add_le_add (le_refl t) hi)
  have base (t : ℝ) : (T 0 t)^2 ≤ 1 := by
    change (if 0 ≤ t then (1 : ℝ) else 0)^2 ≤ 1
    split_ifs <;> norm_num
  have gain := block_convolution_gain p e hp hp0 T ((1/14400 : ℝ)/4) (5/4) (3/2)
    (by norm_num) base (fun _ _ => rfl) step k (s-5/4)
  rw [show s-5/4+3/2 = s+1/4 by ring, show s-5/4+5/4 = s by ring] at gain
  have hpos : 0 < (k : ℝ)+1 := by positivity
  apply (le_div_iff₀ (Real.sqrt_pos.mpr hpos)).mpr
  change (T k (s+1/4) - T k s) * Real.sqrt ((k : ℝ)+1) ≤ 240
  have hs : ((T k (s+1/4) - T k s) * Real.sqrt ((k : ℝ)+1))^2 ≤ (240 : ℝ)^2 := by
    rw [mul_pow, Real.sq_sqrt hpos.le]
    linarith only [gain, sq_nonneg (T (k+1) (s-5/4))]
  apply (le_abs_self _).trans
  simpa only [Real.sqrt_sq_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 240)]
    using Real.sqrt_le_sqrt hs

noncomputable def blockWeightedSquareTail {b : ℕ} (a : Fin b → ℝ) : ℕ → ℝ → ℝ :=
  blockTailProb (fun _ : Cube b => 1/(2 : ℝ)^b) (fun x => (blockWeightedSum a x)^2)

theorem block_weighted_square_replica_flux {b : ℕ} (a : Fin b → ℝ)
    (ha0 : ∀ i, 0 ≤ a i) (ha : ∑ i, a i^2 = 1) (hreg : 2*(∑ i, a i^4) ≤ 1)
    (k : ℕ) (t : ℝ) :
    (∑ i : Fin b, ∑ x : Cube b,
      |blockWeightedSquareTail a k (t + (blockWeightedSum a x)^2) -
       blockWeightedSquareTail a k (t + (blockWeightedSum a (flipAt i x))^2)|) /
        (2 : ℝ)^b ≤ 15360 * Real.sqrt (b : ℝ) / Real.sqrt ((k : ℝ)+1) := by
  classical
  let p := fun _ : Cube b => 1/(2 : ℝ)^b
  let e := fun x : Cube b => (blockWeightedSum a x)^2
  let T := blockTailProb p e
  let Q : ℝ := 240 / Real.sqrt ((k : ℝ)+1)
  have hc : (Fintype.card (Cube b) : ℝ) = (2 : ℝ)^b := by simp [Cube]
  have hp : ∑ x, p x = 1 := by
    simp only [p, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc]
    field_simp
  have hp0 (x : Cube b) : 0 ≤ p x := by dsimp [p]; positivity
  obtain ⟨h₂,h₄,h₆⟩ := blockWeightedMoment_bounds b a
  have avg (j : ℕ) :
      (∑ x : Cube b, p x * (blockWeightedSum a x)^j) = blockWeightedMoment a j 0 := by
    simp only [blockWeightedMoment, zero_add, p, ← Finset.mul_sum] <;> ring
  have he1 : ∑ x, p x * e x = 1 := calc
    _ = blockWeightedMoment a 2 0 := avg 2
    _ = 1 := by simpa [ha] using h₂ 0
  have he2 : (∑ x, p x * (e x)^2) = 3 - 2*∑ i, a i^4 := calc
    _ = ∑ x, p x * (blockWeightedSum a x)^4 := by
      apply Finset.sum_congr rfl
      intro x _
      dsimp only [e]
      ring
    _ = blockWeightedMoment a 4 0 := avg 4
    _ = _ := by simpa [ha] using h₄ 0
  have he3 : (∑ x, p x * (e x)^3) ≤ 15 := calc
    _ = ∑ x, p x * (blockWeightedSum a x)^6 := by
      apply Finset.sum_congr rfl
      intro x _
      dsimp only [e]
      ring
    _ = blockWeightedMoment a 6 0 := avg 6
    _ ≤ _ := by simpa [ha] using h₆ 0
  have small (s : ℝ) : T k (s+1/4) - T k s ≤ Q :=
    blockTailProb_quarter p e hp hp0 (fun x => sq_nonneg _) he1
      (by linarith only [he2,hreg]) he3 k s
  have many (s : ℝ) (j : ℕ) : T k (s+(j : ℝ)/4) - T k s ≤ (j : ℝ)*Q := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.cast_succ, show s + ((j : ℝ)+1)/4 = (s+(j : ℝ)/4)+1/4 by ring]
      linarith only [ih, small (s+(j : ℝ)/4)]
  have step (u : ℝ) : T k (t+(u+2)) - T k (t+u) ≤ 8*Q := by
    simpa only [Nat.cast_ofNat, show (8 : ℝ)/4 = 2 by norm_num, add_assoc]
      using many (t+u) 8
  let fold (s : ℝ) := if 0 ≤ s then s^2 else -(s^2)
  have fa (s : ℝ) : |fold s| = s^2 := by
    dsimp only [fold]
    split_ifs <;> simp [abs_of_nonneg (sq_nonneg s)]
  have fm : Monotone fold := by
    intro u v huv
    by_cases hu : 0 ≤ u
    · simp only [fold, if_pos hu, if_pos (hu.trans huv)]
      exact pow_le_pow_left₀ hu huv 2
    · by_cases hv : 0 ≤ v
      · simp only [fold, if_neg hu, if_pos hv]
        linarith only [sq_nonneg u, sq_nonneg v]
      · simp only [fold, if_neg hu, if_neg hv]
        nlinarith only [mul_nonneg (sub_nonneg.mpr huv) (show 0 ≤ -(u+v) by linarith)]
  have wm : Monotone (blockWeightedSum a) := by
    intro x y h
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (ha0 i)
    have hh := h i
    cases hx : x i <;> cases hy : y i <;> norm_num [cubeCoord, hx, hy] at hh ⊢
    exact (by decide : ¬ (true ≤ false)) hh
  have hvar :
      (∑ x : Cube b, (fold (blockWeightedSum a x) - 0)^2) ≤ (2 : ℝ)^b * 2^2 := by
    have h4le : blockWeightedMoment a 4 0 ≤ (2 : ℝ)^2 := by
      rw [h₄, ha]
      nlinarith only [show 0 ≤ ∑ i, a i^4 from Finset.sum_nonneg fun i _ => by positivity]
    have hb := (div_le_iff₀ (show 0 < (2 : ℝ)^b by positivity)).mp
      (show (∑ x : Cube b, (blockWeightedSum a x)^4)/(2 : ℝ)^b ≤ 2^2 by
        simpa only [blockWeightedMoment, zero_add] using h4le)
    calc
      _ = ∑ x : Cube b, (blockWeightedSum a x)^4 := by
        apply Finset.sum_congr rfl
        intro x _
        rw [sub_zero, ← sq_abs (fold _), fa]
        ring
      _ ≤ _ := by linarith only [hb]
  have hf := block_abs_unate_flux_of_coarse
    (fun x => fold (blockWeightedSum a x)) (fm.comp wm)
    (fun u => T k (t+u))
    (fun _ _ h => blockTailProb_mono p e hp0 k (add_le_add (le_refl t) h))
    0 2 (8*Q) (by norm_num) (by dsimp only [Q]; positivity) step hvar
  simp only [fa] at hf
  calc
    _ ≤ 8*(8*Q)*Real.sqrt (b : ℝ) := hf
    _ = _ := by dsimp only [Q]; ring
```
