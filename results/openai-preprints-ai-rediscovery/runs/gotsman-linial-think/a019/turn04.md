```lean
def syndCode {A : Type*} [AddCommGroup A] {n : ℕ}
    (u : Fin n → A) (x : Cube n) : A :=
  ∑ i, if x i then 0 else u i

private def syndTwist {n : ℕ} (z : Cube n) : Cube n ≃ Cube n where
  toFun x i := if z i then x i else !(x i)
  invFun x i := if z i then x i else !(x i)
  left_inv x := by
    funext i
    cases h : z i <;> simp [h]
  right_inv x := by
    funext i
    cases h : z i <;> simp [h]

private theorem syndCode_twist {A : Type*} [AddCommGroup A] {n : ℕ}
    (u : Fin n → A) (hu : ∀ i, u i + u i = 0) (z x : Cube n) :
    syndCode u (syndTwist z x) = syndCode u z + syndCode u x := by
  unfold syndCode
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases hz : z i <;> cases hx : x i <;> simp [syndTwist, hz, hx, hu]

private theorem syndCode_flip {A : Type*} [AddCommGroup A] {n : ℕ}
    (u : Fin n → A) (hu : ∀ i, u i + u i = 0) (i : Fin n) (x : Cube n) :
    syndCode u (flipAt i x) = syndCode u x + u i := by
  classical
  have h (k : Fin n) :
      (if flipAt i x k then (0 : A) else u k) =
        (if x k then 0 else u k) + (if k = i then u i else 0) := by
    by_cases hk : k = i
    · subst k
      cases hx : x i <;> simp [flipAt, hx, hu]
    · simp [flipAt, hk]
  simp only [syndCode, h, Finset.sum_add_distrib]
  simp

private theorem syndUniform {A : Type*} [AddCommGroup A] [Fintype A] {n : ℕ}
    (u : Fin n → A) (hu : ∀ i, u i + u i = 0)
    (hs : Function.Surjective (syndCode u)) (q : A → ℝ) :
    (∑ x : Cube n, q (syndCode u x)) * (Fintype.card A : ℝ) =
      (2 : ℝ)^n * ∑ a, q a := by
  classical
  have hc : Fintype.card (Cube n) = 2^n := by simp [Cube, Fintype.card_pi]
  have h₁ (a : A) :
      (∑ x : Cube n, q (a + syndCode u x)) = ∑ x : Cube n, q (syndCode u x) := by
    obtain ⟨z, hz⟩ := hs a
    calc
      _ = ∑ x : Cube n, q (syndCode u (syndTwist z x)) := by
        simp only [syndCode_twist u hu, hz]
      _ = _ := (syndTwist z).sum_comp (fun x => q (syndCode u x))
  have h₂ (x : Cube n) : (∑ a, q (a + syndCode u x)) = ∑ a, q a := by
    let e : A ≃ A :=
      { toFun := fun a => a + syndCode u x
        invFun := fun a => a - syndCode u x
        left_inv := by intro a; simp
        right_inv := by intro a; simp }
    exact e.sum_comp q
  calc
    _ = ∑ a : A, ∑ x : Cube n, q (a + syndCode u x) := by
      simp [h₁, nsmul_eq_mul, mul_comm]
    _ = ∑ x : Cube n, ∑ a : A, q (a + syndCode u x) := Finset.sum_comm
    _ = _ := by simp [h₂, hc, nsmul_eq_mul]

noncomputable def syndPolynomial {A J : Type*} [Zero A] [Fintype J] {n : ℕ}
    (m : J → (Fin n →₀ ℕ)) (b : J → A → ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ j, MvPolynomial.monomial (m j) (b j 0)

private theorem syndCharacter {A : Type*} [AddCommGroup A] {n : ℕ}
    (u : Fin n → A) (e : Fin n →₀ ℕ) (b : A → ℝ)
    (hb : ∀ a i, b (a + u i) = b a * (-1 : ℝ)^(e i)) (a : A) (x : Cube n) :
    b (a + syndCode u x) = b a * ∏ i, (cubeCoord x i)^(e i) := by
  classical
  have H (T : Finset (Fin n)) : ∀ t : A,
      b (t + ∑ i ∈ T, (if x i then 0 else u i)) =
        b t * ∏ i ∈ T, (cubeCoord x i)^(e i) := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert i T hi ih =>
      intro t
      rw [Finset.sum_insert hi, Finset.prod_insert hi, ← add_assoc, ih]
      cases h : x i <;> simp [h, cubeCoord, hb, mul_assoc]
  exact H Finset.univ a

private theorem syndEvaluation {A J : Type*} [AddCommGroup A] [Fintype J] {n : ℕ}
    (u : Fin n → A) (m : J → (Fin n →₀ ℕ)) (b : J → A → ℝ)
    (hb : ∀ j a i, b j (a + u i) = b j a * (-1 : ℝ)^(m j i))
    (x : Cube n) :
    polynomialValue (syndPolynomial m b) x = ∑ j, b j (syndCode u x) := by
  classical
  have hprod (e : Fin n →₀ ℕ) :
      (e.prod fun i k => (cubeCoord x i)^k) = ∏ i, (cubeCoord x i)^(e i) := by
    change (∏ i ∈ e.support, (cubeCoord x i)^(e i)) = _
    apply Finset.prod_subset (Finset.subset_univ _)
    intro i _ hi
    have he : e i = 0 := by simpa using hi
    simp [he]
  simp only [polynomialValue, syndPolynomial, map_sum, MvPolynomial.eval_monomial]
  apply Finset.sum_congr rfl
  intro j _
  have hj := syndCharacter u (m j) (b j) (hb j) 0 x
  rw [zero_add] at hj
  rw [hj]
  exact congrArg (fun s : ℝ => b j 0 * s) (hprod (m j))

private theorem syndBounds {A J : Type*} [Zero A] [Fintype J] {n d : ℕ}
    (m : J → (Fin n →₀ ℕ)) (b : J → A → ℝ)
    (hm : ∀ j i, m j i ≤ 1) (hd : ∀ j, (m j).sum (fun _ k => k) ≤ d) :
    IsMultilinear (syndPolynomial m b) ∧ (syndPolynomial m b).totalDegree ≤ d := by
  classical
  have hs (e : Fin n →₀ ℕ) (he : e ∈ (syndPolynomial m b).support) :
      ∃ j, m j = e := by
    by_contra! hh
    apply (MvPolynomial.mem_support_iff.mp he)
    simp [syndPolynomial, MvPolynomial.coeff_monomial, hh]
  constructor
  · intro e he i
    obtain ⟨j, rfl⟩ := hs e he
    exact hm j i
  · apply Finset.sup_le
    intro e he
    obtain ⟨j, rfl⟩ := hs e he
    exact hd j

noncomputable def syndBoundary {A : Type*} [AddCommGroup A] [Fintype A] {n : ℕ}
    (u : Fin n → A) (f : A → ℝ) : ℝ := by
  classical
  exact ∑ i, ∑ a, if f a ≠ f (a + u i) then (1 : ℝ) else 0

noncomputable def syndJump {A : Type*} [AddCommGroup A] (f : A → ℝ) (v a : A) : ℝ :=
  if f a ≠ f (a + v) then 1 else 0

noncomputable def syndReward {A : Type*} [AddCommGroup A] [Fintype A]
    (f : A → ℝ) (v : A) : ℝ :=
  (∑ a, syndJump f v a) / (Fintype.card A : ℝ)

private theorem syndCount {A : Type*} [AddCommGroup A] {n : ℕ}
    (u : Fin n → A) (hu : ∀ i, u i + u i = 0) (t : A) (f : A → ℝ)
    (p : MvPolynomial (Fin n) ℝ)
    (hp : ∀ x, polynomialThreshold p x = f (t + syndCode u x)) (i : Fin n) :
    ((sensitiveVertices (polynomialThreshold p) i).card : ℝ) =
      ∑ x : Cube n, syndJump f (u i) (t + syndCode u x) := by
  classical
  simp only [sensitiveVertices, Finset.card_eq_sum_ones, Nat.cast_sum,
    Finset.sum_filter, syndJump, hp, syndCode_flip u hu, ← add_assoc]
  apply Finset.sum_congr rfl
  intro x _
  split_ifs <;> norm_num

theorem syndExactWitness {A J : Type*} [AddCommGroup A] [Fintype A] [Fintype J]
    {n d : ℕ} (u : Fin n → A) (hu : ∀ i, u i + u i = 0)
    (hs : Function.Surjective (syndCode u))
    (m : J → (Fin n →₀ ℕ)) (b : J → A → ℝ)
    (hm : ∀ j i, m j i ≤ 1) (hd : ∀ j, (m j).sum (fun _ k => k) ≤ d)
    (hb : ∀ j a i, b j (a + u i) = b j a * (-1 : ℝ)^(m j i)) :
    let p := syndPolynomial m b
    IsMultilinear p ∧ p.totalDegree ≤ d ∧
      averageSensitivity (polynomialThreshold p) =
        syndBoundary u (fun a => thresholdSign (∑ j, b j a)) / (Fintype.card A : ℝ) := by
  classical
  let p := syndPolynomial m b
  let f (a : A) := thresholdSign (∑ j, b j a)
  obtain ⟨h₁,h₂⟩ := syndBounds m b hm hd
  refine ⟨h₁,h₂,?_⟩
  have hp (x : Cube n) : polynomialThreshold p x = f (0 + syndCode u x) := by
    rw [zero_add]
    exact congrArg thresholdSign (syndEvaluation u m b hb x)
  have hA : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  calc
    averageSensitivity (polynomialThreshold p) =
        ∑ i, (∑ a, syndJump f (u i) a) / (Fintype.card A : ℝ) := by
      unfold averageSensitivity
      apply Finset.sum_congr rfl
      intro i _
      rw [syndCount u hu 0 f p hp i]
      simp only [zero_add]
      apply (div_eq_div_iff (by positivity) hA).2
      simpa only [mul_comm ((2 : ℝ)^n)] using syndUniform u hu hs (syndJump f (u i))
    _ = syndBoundary u f / (Fintype.card A : ℝ) := by
      simp only [syndBoundary, syndJump, div_eq_mul_inv, Finset.sum_mul]

-- The sampled directions need not generate the table: one translate captures
-- at least the table-average boundary.
theorem syndBestShift {A J : Type*} [AddCommGroup A] [Fintype A] [Fintype J]
    {n d : ℕ} (u : Fin n → A) (hu : ∀ i, u i + u i = 0)
    (m : J → (Fin n →₀ ℕ)) (b : J → A → ℝ)
    (hm : ∀ j i, m j i ≤ 1) (hd : ∀ j, (m j).sum (fun _ k => k) ≤ d)
    (hb : ∀ j a i, b j (a + u i) = b j a * (-1 : ℝ)^(m j i)) :
    ∃ p : MvPolynomial (Fin n) ℝ, IsMultilinear p ∧ p.totalDegree ≤ d ∧
      (∑ i, syndReward (fun a => thresholdSign (∑ j, b j a)) (u i)) ≤
        averageSensitivity (polynomialThreshold p) := by
  classical
  let f (a : A) := thresholdSign (∑ j, b j a)
  let B (t : A) (j : J) (a : A) := b j (t+a)
  let p (t : A) := syndPolynomial m (B t)
  let G (t : A) := averageSensitivity (polynomialThreshold (p t))
  have hb' (t : A) (j : J) (a : A) (i : Fin n) :
      B t j (a+u i) = B t j a * (-1 : ℝ)^(m j i) := by
    simpa only [B, ← add_assoc] using hb j (t+a) i
  have hp (t : A) (x : Cube n) : polynomialThreshold (p t) x = f (t+syndCode u x) :=
    congrArg thresholdSign (syndEvaluation u m (B t) (hb' t) x)
  have hperm (i : Fin n) (x : Cube n) :
      (∑ t, syndJump f (u i) (t + syndCode u x)) = ∑ t, syndJump f (u i) t := by
    let e : A ≃ A :=
      { toFun := fun t => t + syndCode u x
        invFun := fun t => t - syndCode u x
        left_inv := by intro t; simp
        right_inv := by intro t; simp }
    exact e.sum_comp (syndJump f (u i))
  have hc : Fintype.card (Cube n) = 2^n := by simp [Cube, Fintype.card_pi]
  have hcnt (i : Fin n) :
      (∑ t, ((sensitiveVertices (polynomialThreshold (p t)) i).card : ℝ)) =
        (2 : ℝ)^n * ∑ t, syndJump f (u i) t := by
    simp_rw [fun t => syndCount u hu t f (p t) (hp t) i]
    rw [Finset.sum_comm]
    simp [hperm, hc, nsmul_eq_mul]
  have hsum : (∑ t, G t) = ∑ i, ∑ t, syndJump f (u i) t := by
    simp only [G, averageSensitivity]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_div, hcnt i]
    field_simp
  obtain ⟨t, _, ht⟩ := Finset.exists_max_image Finset.univ G Finset.univ_nonempty
  have hle : (∑ a, G a) ≤ ∑ _a : A, G t :=
    Finset.sum_le_sum fun a ha => ht a ha
  rw [hsum] at hle
  obtain ⟨h₁,h₂⟩ := syndBounds m (B t) hm hd
  refine ⟨p t,h₁,h₂,?_⟩
  change (∑ i, syndReward f (u i)) ≤ G t
  simp only [syndReward, ← Finset.sum_div]
  apply (div_le_iff₀ (show (0:ℝ) < Fintype.card A by exact_mod_cast Fintype.card_pos)).2
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_comm (Fintype.card A : ℝ)] using hle

private theorem syndMomentSelection {A J : Type*} [Fintype A] [Nonempty A] [Fintype J]
    (w : A → ℝ) (hw₀ : ∀ a, 0 ≤ w a) (hw : (∑ a, w a) = 1)
    (r : A → ℝ) (hit : J → A → ℕ) (n : ℕ) (cost : J → ℝ) :
    let μ := ∑ a, w a * r a
    let L (j : J) := ∑ a, w a * (2 : ℝ)^(hit j a)
    ∃ u : Fin n → A, (n : ℝ)*μ - (∑ j, cost j * (L j)^n) ≤
      (∑ i, r (u i)) - ∑ j, cost j * (2 : ℝ)^(∑ i, hit j (u i)) := by
  classical
  let μ := ∑ a, w a * r a
  let L (j : J) := ∑ a, w a * (2 : ℝ)^(hit j a)
  change ∃ u : Fin n → A, (n : ℝ)*μ - (∑ j, cost j * (L j)^n) ≤
    (∑ i, r (u i)) - ∑ j, cost j * (2 : ℝ)^(∑ i, hit j (u i))
  induction n generalizing cost with
  | zero => exact ⟨Fin.elim0, by simp⟩
  | succ k ih =>
    let F (a : A) := r a + (k : ℝ)*μ -
      ∑ j, (cost j * (2 : ℝ)^(hit j a)) * (L j)^k
    have hcol (j : J) :
        (∑ a, w a * ((cost j * (2 : ℝ)^(hit j a)) * (L j)^k)) =
          cost j * (L j)^(k+1) := by
      calc
        _ = ∑ a, (w a * (2 : ℝ)^(hit j a)) * (cost j * (L j)^k) := by
          apply Finset.sum_congr rfl
          intro a _
          ring
        _ = _ := by
          rw [← Finset.sum_mul, pow_succ]
          change L j * (cost j * (L j)^k) = _
          ring
    have hcols :
        (∑ a, ∑ j, w a * ((cost j * (2 : ℝ)^(hit j a)) * (L j)^k)) =
          ∑ j, cost j * (L j)^(k+1) :=
      Finset.sum_comm.trans (Finset.sum_congr rfl fun j _ => hcol j)
    have hmean : (∑ a, w a * F a) = ((k+1 : ℕ) : ℝ)*μ -
        ∑ j, cost j * (L j)^(k+1) := by
      simp only [F, mul_sub, mul_add, Finset.mul_sum, Finset.sum_sub_distrib,
        Finset.sum_add_distrib, hcols, ← Finset.sum_mul, hw, one_mul, Nat.cast_succ]
      change μ + (k : ℝ)*μ - _ = _
      ring
    obtain ⟨a, _, hmax⟩ := Finset.exists_max_image Finset.univ F Finset.univ_nonempty
    have ha : ((k+1 : ℕ) : ℝ)*μ - (∑ j, cost j * (L j)^(k+1)) ≤ F a := by
      rw [← hmean]
      calc
        _ ≤ ∑ v, w v * F a := Finset.sum_le_sum fun v hv =>
          mul_le_mul_of_nonneg_left (hmax v hv) (hw₀ v)
        _ = _ := by rw [← Finset.sum_mul, hw, one_mul]
    obtain ⟨u, hu⟩ := ih (fun j => cost j * (2 : ℝ)^(hit j a))
    refine ⟨Fin.cons a u, ?_⟩
    have hx (j : J) :
        (cost j * (2 : ℝ)^(hit j a)) * (2 : ℝ)^(∑ i, hit j (u i)) =
          cost j * (2 : ℝ)^(hit j a + ∑ i, hit j (u i)) := by rw [pow_add, mul_assoc]
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    simp only [hx] at hu
    dsimp only [F] at ha
    linarith only [ha, hu]

-- A fractional direction table is enough; columns are selected by conditional
-- expectations. For binary hits the exponential moment is 1 + the hit probability.
theorem syndFractionalWitness {A J : Type*} [AddCommGroup A] [Fintype A] [Fintype J]
    (htwo : ∀ v : A, v+v=0) (b : J → A → ℝ) (hit : J → A → ℕ)
    (hbit : ∀ j v, hit j v ≤ 1)
    (hb : ∀ j a v, b j (a+v) = b j a * (-1 : ℝ)^(hit j v))
    (w : A → ℝ) (hw₀ : ∀ v, 0 ≤ w v) (hw : (∑ v, w v) = 1)
    (n d : ℕ) (hn : 0 < n) (τ : ℝ) (hτ : 0 < τ)
    (hgap : τ + (∑ j, (∑ v, w v * (2 : ℝ)^(hit j v))^n) / (2 : ℝ)^d ≤
      ∑ v, w v * syndReward (fun a => thresholdSign (∑ j, b j a)) v) :
    ∃ p : MvPolynomial (Fin n) ℝ, IsMultilinear p ∧ p.totalDegree ≤ d ∧
      (n : ℝ)*τ ≤ averageSensitivity (polynomialThreshold p) := by
  classical
  let f (a : A) := thresholdSign (∑ j, b j a)
  let r := syndReward f
  let L (j : J) := ∑ v, w v * (2 : ℝ)^(hit j v)
  let c := (n : ℝ)/(2 : ℝ)^d
  obtain ⟨u, hu⟩ := syndMomentSelection w hw₀ hw r hit n (fun _ => c)
  change (n : ℝ)*(∑ v, w v * r v) - (∑ j, c*(L j)^n) ≤
    (∑ i, r (u i)) - ∑ j, c*(2 : ℝ)^(∑ i, hit j (u i)) at hu
  have hg : (n : ℝ)*τ ≤ (n : ℝ)*(∑ v, w v * r v) - ∑ j, c*(L j)^n := by
    rw [← Finset.mul_sum]
    change τ + (∑ j, (L j)^n)/(2 : ℝ)^d ≤ ∑ v, w v * r v at hgap
    have H := mul_le_mul_of_nonneg_left hgap (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    simp only [c, div_eq_mul_inv] at H ⊢
    linarith only [H]
  have hg' := hg.trans hu
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hterm (j : J) : 0 ≤ c*(2 : ℝ)^(∑ i, hit j (u i)) := by positivity
  have hpen := Finset.sum_nonneg (s := Finset.univ) fun j _ => hterm j
  have hr (v : A) : r v ≤ 1 := by
    apply (div_le_iff₀ (show (0:ℝ) < Fintype.card A by exact_mod_cast Fintype.card_pos)).2
    calc
      (∑ a, syndJump f v a) ≤ ∑ _a : A, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro a _
        unfold syndJump
        split_ifs <;> norm_num
      _ = _ := by simp
  have hsum : (∑ i, r (u i)) ≤ (n : ℝ) := by
    calc
      _ ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => hr (u i)
      _ = _ := by simp
  have hdeg (j : J) : (∑ i, hit j (u i)) ≤ d := by
    by_contra! hh
    have hpow : (2 : ℝ)^d ≤ (2 : ℝ)^(∑ i, hit j (u i)) :=
      pow_le_pow_right₀ (by norm_num) hh.le
    have hlarge : (n : ℝ) ≤ c*(2 : ℝ)^(∑ i, hit j (u i)) := by
      calc
        _ = c*(2 : ℝ)^d := (div_mul_cancel₀ _ (by positivity)).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hpow hc
    have hs := Finset.single_le_sum (fun j _ => hterm j) (Finset.mem_univ j)
    linarith only [hg', hsum, hlarge, hs, mul_pos (Nat.cast_pos.mpr hn : (0:ℝ) < n) hτ]
  let m (j : J) : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => hit j (u i))
  have hm (j : J) (i : Fin n) : m j i = hit j (u i) := by simp [m]
  have hd (j : J) : (m j).sum (fun _ k => k) ≤ d := by
    calc
      _ = ∑ i, m j i := by
        change (∑ i ∈ (m j).support, m j i) = _
        apply Finset.sum_subset (Finset.subset_univ _)
        intro i _ hi
        simpa using hi
      _ ≤ d := by simpa only [hm] using hdeg j
  obtain ⟨p,hml,hpd,hI⟩ := syndBestShift u (fun i => htwo (u i)) m b
    (fun j i => by simpa only [hm] using hbit j (u i)) hd
    (fun j a i => by simpa only [hm] using hb j a (u i))
  refine ⟨p,hml,hpd,le_trans ?_ hI⟩
  change (n : ℝ)*τ ≤ ∑ i, r (u i)
  linarith only [hg', hpen]
```
