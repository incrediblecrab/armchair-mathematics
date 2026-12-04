```lean
def signedBucketVertex {n k : ℕ} (b : Fin n → Fin k) (s : Cube n)
    (x : Cube k) : Cube n :=
  fun i => if s i then x (b i) else !(x (b i))

private theorem sbp_reduce {n k : ℕ} (b : Fin n → Fin k) (S : Finset (Fin n)) :
    ∃ T : Finset (Fin k), T.card ≤ S.card ∧ ∀ x : Cube k,
      (∏ i ∈ S, cubeCoord x (b i)) = ∏ j ∈ T, cubeCoord x j := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp⟩
  | @insert a S ha ih =>
    obtain ⟨T, ht, hv⟩ := ih
    by_cases hb : b a ∈ T
    · refine ⟨T.erase (b a), ?_, ?_⟩
      · exact (Finset.card_le_card (Finset.erase_subset _ _)).trans
          (ht.trans (Finset.card_le_card (Finset.subset_insert _ _)))
      · intro x
        rw [Finset.prod_insert ha, hv x,
          ← Finset.mul_prod_erase T (fun j => cubeCoord x j) hb]
        cases h : x (b a) <;> simp [cubeCoord, h]
    · refine ⟨insert (b a) T, ?_, ?_⟩
      · simpa [ha, hb] using Nat.succ_le_succ ht
      · intro x
        rw [Finset.prod_insert ha, Finset.prod_insert hb, hv x]

private def sbpMask {k : ℕ} (T : Finset (Fin k)) : Fin k →₀ ℕ where
  support := T
  toFun := fun j => if j ∈ T then 1 else 0
  mem_support_toFun := by
    intro j
    by_cases h : j ∈ T <;> simp [h]

private theorem sbp_degree_member {n : ℕ} {p : MvPolynomial (Fin n) ℝ}
    {m : Fin n →₀ ℕ} (hm : m ∈ p.support) :
    m.sum (fun _ e => e) ≤ p.totalDegree :=
  Finset.le_sup (f := fun u : Fin n →₀ ℕ => u.sum fun _ e => e) hm

private theorem sbp_pull {n k : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (hp : IsMultilinear p) (b : Fin n → Fin k) (s : Cube n) :
    ∃ q : MvPolynomial (Fin k) ℝ, IsMultilinear q ∧
      q.totalDegree ≤ p.totalDegree ∧ ∀ x : Cube k,
        polynomialValue q x = polynomialValue p (signedBucketVertex b s x) := by
  classical
  choose T hcard hval using sbp_reduce b
  let Q (m : Fin n →₀ ℕ) : MvPolynomial (Fin k) ℝ :=
    MvPolynomial.monomial (sbpMask (T m.support))
      (p.coeff m * ∏ i ∈ m.support, cubeCoord s i)
  let q := ∑ m ∈ p.support, Q m
  have horig (e : Fin k →₀ ℕ) (he : e ∈ q.support) :
      ∃ m ∈ p.support, sbpMask (T m.support) = e := by
    by_contra! h
    apply (MvPolynomial.mem_support_iff.mp he)
    simp only [q, MvPolynomial.coeff_sum]
    apply Finset.sum_eq_zero
    intro m hm
    simp [Q, MvPolynomial.coeff_monomial, h m hm, Ne.symm (h m hm)]
  refine ⟨q, ?_, ?_, ?_⟩
  · intro e he i
    obtain ⟨m, _, rfl⟩ := horig e he
    change (if i ∈ T m.support then 1 else 0 : ℕ) ≤ 1
    split <;> decide
  · change q.support.sup (fun e => e.sum fun _ v => v) ≤ p.totalDegree
    apply Finset.sup_le
    intro e he
    obtain ⟨m, hm, rfl⟩ := horig e he
    have hmass (U : Finset (Fin k)) :
        (sbpMask U).sum (fun _ e => e) = U.card := by
      change (∑ j ∈ U, (if j ∈ U then 1 else 0 : ℕ)) = U.card
      calc
        _ = ∑ _j ∈ U, (1 : ℕ) := Finset.sum_congr rfl fun j hj => if_pos hj
        _ = _ := by simp
    calc
      _ = (T m.support).card := hmass _
      _ ≤ m.support.card := hcard _
      _ ≤ m.sum (fun _ v => v) := by
        change m.support.card ≤ ∑ j ∈ m.support, m j
        calc
          _ = ∑ _j ∈ m.support, (1 : ℕ) := by simp
          _ ≤ _ := Finset.sum_le_sum fun j hj => by
            have := Finsupp.mem_support_iff.mp hj
            omega
      _ ≤ p.totalDegree := sbp_degree_member hm
  · intro x
    have hnew (U : Finset (Fin k)) :
        (sbpMask U).prod (fun j e => cubeCoord x j ^ e) =
          ∏ j ∈ U, cubeCoord x j := by
      change (∏ j ∈ U, cubeCoord x j ^ (if j ∈ U then 1 else 0 : ℕ)) = _
      exact Finset.prod_congr rfl fun j hj => by rw [if_pos hj, pow_one]
    have hold (m : Fin n →₀ ℕ) (hm : m ∈ p.support) :
        m.prod (fun i e => cubeCoord (signedBucketVertex b s x) i ^ e) =
          (∏ i ∈ m.support, cubeCoord s i) * ∏ j ∈ T m.support, cubeCoord x j := by
      change (∏ i ∈ m.support, cubeCoord (signedBucketVertex b s x) i ^ m i) = _
      rw [← hval m.support x, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i hi
      have h₁ := hp m hm i
      have h₂ := Finsupp.mem_support_iff.mp hi
      rw [show m i = 1 by omega, pow_one]
      cases hs : s i <;> cases hx : x (b i) <;>
        norm_num [signedBucketVertex, cubeCoord, hs, hx]
    calc
      polynomialValue q x = ∑ m ∈ p.support, MvPolynomial.eval (cubeCoord x) (Q m) := by
        simp only [polynomialValue, q, map_sum]
      _ = ∑ m ∈ p.support, MvPolynomial.eval (cubeCoord (signedBucketVertex b s x))
          (MvPolynomial.monomial m (p.coeff m)) := by
        apply Finset.sum_congr rfl
        intro m hm
        simp only [Q, MvPolynomial.eval_monomial, hnew, hold m hm]
        ring
      _ = polynomialValue p (signedBucketVertex b s x) := by
        unfold polynomialValue
        rw [← map_sum]
        exact congrArg (MvPolynomial.eval (cubeCoord (signedBucketVertex b s x)))
          (MvPolynomial.as_sum p).symm

theorem signedBucketPriority_exists {n k : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (hp : IsMultilinear p) (stages : List ((Fin n → Fin k) × Cube n × Bool)) :
    ∃ q : MvPolynomial (Fin k) ℝ, IsMultilinear q ∧ q.totalDegree ≤ p.totalDegree ∧
      ∀ x : Cube k, polynomialThreshold q x =
        stages.foldr (fun a later =>
          let v := (if a.2.2 then (1 : ℝ) else -1) *
            polynomialValue p (signedBucketVertex a.1 a.2.1 x)
          if v = 0 then later else thresholdSign v) 1 := by
  classical
  induction stages with
  | nil =>
    refine ⟨0, ?_, ?_, ?_⟩
    · simp [IsMultilinear]
    · simp
    · intro x
      norm_num [polynomialThreshold, polynomialValue, thresholdSign]
  | cons a rest ih =>
    obtain ⟨r, hr, hdr, hev⟩ := sbp_pull p hp a.1 a.2.1
    obtain ⟨t, ht, hdt, htail⟩ := ih
    let w : ℝ := if a.2.2 then 1 else -1
    let V (x : Cube k) := w * polynomialValue r x
    let W (x : Cube k) := polynomialValue t x
    let M : ℝ := 1 + ∑ x : Cube k, |W x / V x|
    let q : MvPolynomial (Fin k) ℝ := MvPolynomial.C (M * w) * r + t
    have hmem (m : Fin k →₀ ℕ) (hm : m ∈ q.support) :
        m ∈ r.support ∨ m ∈ t.support := by
      by_cases hrm : m ∈ r.support
      · exact Or.inl hrm
      by_cases htm : m ∈ t.support
      · exact Or.inr htm
      exfalso
      apply (MvPolynomial.mem_support_iff.mp hm)
      simp [MvPolynomial.mem_support_iff] at hrm htm
      have h (c : ℝ) : (MvPolynomial.C c * r + t).coeff m = 0 := by
        simp [MvPolynomial.coeff_C_mul, hrm, htm]
      exact h (M * w)
    have hqv (x : Cube k) : polynomialValue q x = M * V x + W x := by
      simp [q, V, W, polynomialValue, mul_assoc]
    have hdominates (x : Cube k) (hx : V x ≠ 0) :
        thresholdSign (M * V x + W x) = thresholdSign (V x) := by
      have hle : |W x / V x| ≤ ∑ y : Cube k, |W y / V y| :=
        Finset.single_le_sum (f := fun y : Cube k => |W y / V y|)
          (fun y _ => abs_nonneg _) (Finset.mem_univ x)
      have hlt : |W x / V x| < M := by dsimp only [M]; linarith
      have hpos : 0 < M + W x / V x := by linarith [(abs_lt.mp hlt).1]
      rw [show M * V x + W x = (M + W x / V x) * V x by
        rw [add_mul M (W x / V x) (V x), div_mul_cancel₀ _ hx]]
      rcases lt_or_gt_of_ne hx with hn | hp'
      · simp [thresholdSign, not_le.mpr hn, not_le.mpr (mul_neg_of_pos_of_neg hpos hn)]
      · simp [thresholdSign, hp'.le, (mul_pos hpos hp').le]
    refine ⟨q, ?_, ?_, ?_⟩
    · intro m hm i
      rcases hmem m hm with h | h
      · exact hr m h i
      · exact ht m h i
    · change q.support.sup (fun e => e.sum fun _ v => v) ≤ p.totalDegree
      apply Finset.sup_le
      intro m hm
      rcases hmem m hm with h | h
      · exact (sbp_degree_member h).trans hdr
      · exact (sbp_degree_member h).trans hdt
    · intro x
      simp only [List.foldr_cons, ← hev x]
      change thresholdSign (polynomialValue q x) =
        (if V x = 0 then _ else thresholdSign (V x))
      rw [hqv x]
      by_cases hz : V x = 0
      · rw [if_pos hz, hz, mul_zero, zero_add]
        exact htail x
      · rw [if_neg hz]
        exact hdominates x hz

noncomputable def bucketPairHit (a b : ℝ) : ℝ :=
  if a = 0 ∧ b = 0 then 0 else 1

private noncomputable def sbpDiff (a b : ℝ) : ℝ := if a ≠ b then 1 else 0

private noncomputable def sbpHead (a : ℝ) (s : Bool) (later : ℝ) : ℝ :=
  let v := (if s then (1 : ℝ) else -1) * a
  if v = 0 then later else thresholdSign v

set_option maxHeartbeats 2000000 in
private theorem sbp_pair (a b c d : ℝ) (hc : c = 1 ∨ c = -1) (hd : d = 1 ∨ d = -1) :
    sbpDiff (sbpHead a true c) (sbpHead b true d) +
      sbpDiff (sbpHead a false c) (sbpHead b false d) - 2 * sbpDiff c d =
      |vcG a - vcG b| - 2 * bucketPairHit a b * sbpDiff c d := by
  have tr (t : ℝ) :
      (t < 0 ∧ t ≠ 0 ∧ (¬ 0 ≤ t) ∧ t ≤ 0) ∨ t = 0 ∨
      (0 < t ∧ t ≠ 0 ∧ 0 ≤ t ∧ (¬ t ≤ 0)) := by
    rcases lt_trichotomy t 0 with h | h | h
    · exact Or.inl ⟨h, h.ne, not_le.mpr h, h.le⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨h, h.ne', h.le, not_le.mpr h⟩)
  rcases tr a with ⟨ha, han, has, hat⟩ | rfl | ⟨ha, han, has, hat⟩ <;>
    rcases tr b with ⟨hb, hbn, hbs, hbt⟩ | rfl | ⟨hb, hbn, hbs, hbt⟩ <;>
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;>
    norm_num [sbpHead, sbpDiff, vcG, thresholdSign, bucketPairHit, *]

private theorem sbp_best {β γ : Type*} [Fintype β] [Nonempty γ]
    (F : γ → β → ℝ) (hs : ∀ l x, F l x = 1 ∨ F l x = -1)
    (score : (β → ℝ) → ℝ) : ∃ l, ∀ m, score (F m) ≤ score (F l) := by
  classical
  let code (l : γ) (x : β) : Bool := decide (F l x = 1)
  let decode (f : β → Bool) (x : β) : ℝ := if f x then 1 else -1
  have inv (l : γ) : decode (code l) = F l := by
    funext x
    rcases hs l x with h | h <;> norm_num [code, decode, h]
  let T := (Finset.univ : Finset (β → Bool)).filter fun f => ∃ l, code l = f
  have mem (l : γ) : code l ∈ T :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨l, rfl⟩⟩
  have hne : T.Nonempty := ⟨_, mem (Classical.choice (inferInstance : Nonempty γ))⟩
  obtain ⟨f, hf, hmax⟩ := Finset.exists_max_image T (fun h => score (decode h)) hne
  obtain ⟨l, rfl⟩ := (Finset.mem_filter.mp hf).2
  exact ⟨l, fun m => by simpa only [inv] using hmax _ (mem m)⟩

private theorem sbp_edges {k : ℕ} (f : Cube k → ℝ) :
    averageSensitivity f * (2 : ℝ)^k =
      ∑ e : Fin k × Cube k, sbpDiff (f e.2) (f (flipAt e.1 e.2)) := by
  classical
  unfold averageSensitivity
  rw [Finset.sum_mul, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [div_mul_cancel₀ _ (by positivity)]
  calc
    _ = ∑ _x ∈ sensitiveVertices f i, (1 : ℝ) := by simp
    _ = _ := by
      unfold sensitiveVertices
      rw [Finset.sum_filter] <;> rfl

theorem signedBucketExtraction_exists {n k : ℕ} {α : Type*} [Fintype α]
    (p : MvPolynomial (Fin n) ℝ) (hp : IsMultilinear p)
    (b : α → Fin n → Fin k) (s : α → Cube n) :
    let v (a : α) (x : Cube k) := polynomialValue p (signedBucketVertex (b a) (s a) x)
    ∃ q : MvPolynomial (Fin k) ℝ, IsMultilinear q ∧ q.totalDegree ≤ p.totalDegree ∧
      (∑ e : Fin k × Cube k,
        (∑ a : α, |vcG (v a e.2) - vcG (v a (flipAt e.1 e.2))|) /
        (∑ a : α, bucketPairHit (v a e.2) (v a (flipAt e.1 e.2)))) ≤
        2 * (averageSensitivity (polynomialThreshold q) * (2 : ℝ)^k) := by
  classical
  let v (a : α) (x : Cube k) := polynomialValue p (signedBucketVertex (b a) (s a) x)
  let Stage := (Fin n → Fin k) × Cube n × Bool
  let F (L : List Stage) (x : Cube k) : ℝ := L.foldr (fun a later =>
    sbpHead (polynomialValue p (signedBucketVertex a.1 a.2.1 x)) a.2.2 later) 1
  have realises (L : List Stage) : ∃ q : MvPolynomial (Fin k) ℝ,
      IsMultilinear q ∧ q.totalDegree ≤ p.totalDegree ∧ polynomialThreshold q = F L := by
    obtain ⟨q, hq, hd, he⟩ := signedBucketPriority_exists p hp L
    exact ⟨q, hq, hd, funext he⟩
  have hpm (L : List Stage) (x : Cube k) : F L x = 1 ∨ F L x = -1 := by
    obtain ⟨q, _, _, he⟩ := realises L
    rw [← he]
    unfold polynomialThreshold thresholdSign
    split <;> simp
  let D (f : Cube k → ℝ) (e : Fin k × Cube k) := sbpDiff (f e.2) (f (flipAt e.1 e.2))
  let B (a : α) (e : Fin k × Cube k) := |vcG (v a e.2) - vcG (v a (flipAt e.1 e.2))|
  let H (a : α) (e : Fin k × Cube k) := bucketPairHit (v a e.2) (v a (flipAt e.1 e.2))
  let m (e : Fin k × Cube k) := ∑ a : α, H a e
  let w (e : Fin k × Cube k) := (m e)⁻¹
  let score (f : Cube k → ℝ) := ∑ e, D f e * w e
  obtain ⟨L, hmax⟩ := sbp_best F hpm score
  let step (a : α) (u : Bool) : List Stage := (b a, s a, u) :: L
  have pair (a : α) (e : Fin k × Cube k) :
      D (F (step a true)) e + D (F (step a false)) e - 2 * D (F L) e =
        B a e - 2 * H a e * D (F L) e :=
    sbp_pair (v a e.2) (v a (flipAt e.1 e.2)) _ _ (hpm L _) (hpm L _)
  have sep (a : α) : (∑ e, B a e * w e) ≤
      ∑ e, (2 * D (F L) e * w e) * H a e := by
    have id : (∑ e, B a e * w e) - (∑ e, (2 * D (F L) e * w e) * H a e) =
        score (F (step a true)) + score (F (step a false)) - 2 * score (F L) := by
      dsimp only [score]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      simp only [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro e _
      calc
        _ = (B a e - 2 * H a e * D (F L) e) * w e := by ring
        _ = _ := by rw [← pair a e]; ring
    linarith only [id, hmax (step a true), hmax (step a false)]
  have upper (e : Fin k × Cube k) :
      (∑ a : α, (2 * D (F L) e * w e) * H a e) ≤ 2 * D (F L) e := by
    rw [← Finset.mul_sum]
    change 2 * D (F L) e * (m e)⁻¹ * m e ≤ 2 * D (F L) e
    by_cases hz : m e = 0
    · rw [hz, mul_zero]
      have hh : 0 ≤ D (F L) e := by
        change 0 ≤ (if _ then (1 : ℝ) else 0)
        split <;> norm_num
      linarith
    · rw [mul_assoc (2 * D (F L) e) (m e)⁻¹ (m e), inv_mul_cancel₀ hz, mul_one]
  obtain ⟨q, hq, hd, he⟩ := realises L
  refine ⟨q, hq, hd, ?_⟩
  rw [sbp_edges, he]
  change (∑ e, (∑ a, B a e) / m e) ≤ 2 * ∑ e, D (F L) e
  calc
    _ = ∑ e, ∑ a, B a e * w e := by simp only [w, div_eq_mul_inv, Finset.sum_mul]
    _ = ∑ a, ∑ e, B a e * w e := Finset.sum_comm
    _ ≤ ∑ a, ∑ e, (2 * D (F L) e * w e) * H a e :=
      Finset.sum_le_sum fun a _ => sep a
    _ = ∑ e, ∑ a, (2 * D (F L) e * w e) * H a e := Finset.sum_comm
    _ ≤ ∑ e, 2 * D (F L) e := Finset.sum_le_sum fun e _ => upper e
    _ = _ := by rw [Finset.mul_sum]

private def bwnFactor (m v : Bool) : ℝ :=
  if m then (if v then 1 else -1) else 1

def bucketWalshChar {n : ℕ} (m x : Cube n) : ℝ :=
  ∏ i, bwnFactor (m i) (x i)

noncomputable def bucketWalshCoeff {n : ℕ} (g : Cube n → ℝ) (m : Cube n) : ℝ :=
  (∑ x, g x * bucketWalshChar m x) / (2 : ℝ)^n

def bucketWalshLevel {n : ℕ} (m : Cube n) : ℕ :=
  (Finset.univ.filter fun i => m i = true).card

noncomputable def bucketNoiseSpectrum {n : ℕ} (g : Cube n → ℝ) (r : ℝ) : ℝ :=
  ∑ m, (bucketWalshCoeff g m)^2 * r^(bucketWalshLevel m)

private theorem bwn_orth {n : ℕ} (x y : Cube n) :
    (∑ m : Cube n, bucketWalshChar m x * bucketWalshChar m y) =
      if x = y then (2 : ℝ)^n else 0 := by
  classical
  let f (i : Fin n) (a : Bool) := bwnFactor a (x i) * bwnFactor a (y i)
  simp only [bucketWalshChar, ← Finset.prod_mul_distrib]
  change (∑ m : Cube n, ∏ i, f i (m i)) = _
  rw [← Fintype.prod_sum]
  have hf (i : Fin n) : (∑ a, f i a) = if x i = y i then 2 else 0 := by
    rw [Fintype.sum_bool]
    cases hx : x i <;> cases hy : y i <;> norm_num [f, bwnFactor, hx, hy]
  simp_rw [hf]
  by_cases he : x = y
  · subst y
    simp
  · obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! h
      exact he (funext h)
    rw [if_neg he]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

theorem bucketWalsh_invert {n : ℕ} (g : Cube n → ℝ) (x : Cube n) :
    (∑ m, bucketWalshCoeff g m * bucketWalshChar m x) = g x := by
  classical
  calc
    _ = (∑ m : Cube n, ∑ y : Cube n,
          g y * (bucketWalshChar m y * bucketWalshChar m x)) / (2 : ℝ)^n := by
      simp only [bucketWalshCoeff, div_eq_mul_inv, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro m _
      apply Finset.sum_congr rfl
      intro y _
      ring
    _ = (∑ y : Cube n, g y * ∑ m : Cube n,
          bucketWalshChar m y * bucketWalshChar m x) / (2 : ℝ)^n := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = _ := by simp [bwn_orth, mul_ite, (by positivity : (2 : ℝ)^n ≠ 0)]

private noncomputable def bwnMean {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  (∑ a, f a) / (Fintype.card α : ℝ)

private theorem bwn_mean_pi {n : ℕ} {α : Type*} [Fintype α] (f : Fin n → α → ℝ) :
    bwnMean (fun u : Fin n → α => ∏ i, f i (u i)) = ∏ i, bwnMean (f i) := by
  classical
  unfold bwnMean
  rw [← Fintype.prod_sum, Finset.prod_div_distrib] <;> simp [Fintype.card_fun]

private theorem bwn_mean_sum {α β : Type*} [Fintype α] [Fintype β]
    (f : β → α → ℝ) :
    bwnMean (fun u => ∑ i, f i u) = ∑ i, bwnMean (f i) := by
  simp only [bwnMean, div_eq_mul_inv, Finset.sum_mul]
  exact Finset.sum_comm

private theorem bwn_mean_scale {α : Type*} [Fintype α] (c : ℝ) (f : α → ℝ) :
    bwnMean (fun u => c * f u) = c * bwnMean f := by
  unfold bwnMean
  rw [← Finset.mul_sum]
  ring

private def bwnRead {k : ℕ} (z : Fin k × Bool) (x : Cube k) : Bool :=
  if z.2 then x z.1 else !(x z.1)

private def bwnVertex {n k : ℕ} (u : Fin n → Fin k × Bool) (x : Cube k) : Cube n :=
  fun i => bwnRead (u i) x

private noncomputable def bwnOverlap {k : ℕ} (x y : Cube k) : ℝ :=
  bwnMean (fun i => cubeCoord x i * cubeCoord y i)

private theorem bwn_local {k : ℕ} (hk : 0 < k) (x y : Cube k) (a b : Bool) :
    bwnMean (fun z : Fin k × Bool =>
      bwnFactor a (bwnRead z x) * bwnFactor b (bwnRead z y)) =
      if a = b then (if a then bwnOverlap x y else 1) else 0 := by
  have h (i : Fin k) :
      (∑ s : Bool, bwnFactor a (bwnRead (i,s) x) * bwnFactor b (bwnRead (i,s) y)) =
        if a = b then (if a then 2 * (cubeCoord x i * cubeCoord y i) else 2) else 0 := by
    rw [Fintype.sum_bool]
    cases a <;> cases b <;> cases hx : x i <;> cases hy : y i <;>
      norm_num [bwnRead, bwnFactor, cubeCoord, hx, hy]
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  unfold bwnMean
  rw [Fintype.sum_prod_type]
  simp_rw [h]
  cases a <;> cases b <;>
    simp [bwnOverlap, bwnMean, Fintype.card_prod, ← Finset.mul_sum, hk'] <;>
    field_simp [hk'] <;> ring

private theorem bwn_char_kernel {n k : ℕ} (hk : 0 < k) (x y : Cube k) (m l : Cube n) :
    bwnMean (fun u : Fin n → Fin k × Bool =>
      bucketWalshChar m (bwnVertex u x) * bucketWalshChar l (bwnVertex u y)) =
      if m = l then (bwnOverlap x y)^(bucketWalshLevel m) else 0 := by
  classical
  let f (i : Fin n) (z : Fin k × Bool) :=
    bwnFactor (m i) (bwnRead z x) * bwnFactor (l i) (bwnRead z y)
  simp only [bucketWalshChar, ← Finset.prod_mul_distrib]
  change bwnMean (fun u : Fin n → Fin k × Bool => ∏ i, f i (u i)) = _
  rw [bwn_mean_pi]
  have hf (i : Fin n) : bwnMean (f i) =
      if m i = l i then (if m i then bwnOverlap x y else 1) else 0 :=
    bwn_local hk x y (m i) (l i)
  simp_rw [hf]
  by_cases he : m = l
  · subst l
    simp [bucketWalshLevel, ← Finset.prod_filter]
  · obtain ⟨i, hi⟩ : ∃ i, m i ≠ l i := by
      by_contra! h
      exact he (funext h)
    rw [if_neg he]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

private theorem bwn_kernel {n k : ℕ} (hk : 0 < k) (g : Cube n → ℝ) (x y : Cube k) :
    bwnMean (fun u : Fin n → Fin k × Bool =>
      g (bwnVertex u x) * g (bwnVertex u y)) =
      bucketNoiseSpectrum g (bwnOverlap x y) := by
  classical
  have he (u : Fin n → Fin k × Bool) : g (bwnVertex u x) * g (bwnVertex u y) =
      ∑ m : Cube n, ∑ l : Cube n,
        (bucketWalshCoeff g m * bucketWalshCoeff g l) *
        (bucketWalshChar m (bwnVertex u x) * bucketWalshChar l (bwnVertex u y)) := by
    calc
      _ = (∑ m, bucketWalshCoeff g m * bucketWalshChar m (bwnVertex u x)) *
          (∑ l, bucketWalshCoeff g l * bucketWalshChar l (bwnVertex u y)) := by
        rw [bucketWalsh_invert, bucketWalsh_invert]
      _ = _ := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro m _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro l _
        ring
  simp_rw [he, bwn_mean_sum, bwn_mean_scale, bwn_char_kernel hk]
  simp [bucketNoiseSpectrum, mul_ite, pow_two]

private theorem bwn_self {k : ℕ} (hk : 0 < k) (x : Cube k) : bwnOverlap x x = 1 := by
  have h (i : Fin k) : cubeCoord x i * cubeCoord x i = 1 := by
    cases hx : x i <;> norm_num [cubeCoord, hx]
  simp [bwnOverlap, bwnMean, h, (by exact_mod_cast hk.ne' : (k : ℝ) ≠ 0)]

private theorem bwn_edge {k : ℕ} (hk : 0 < k) (x : Cube k) (i : Fin k) :
    bwnOverlap x (flipAt i x) = 1 - 2 / (k : ℝ) := by
  have h (j : Fin k) : cubeCoord x j * cubeCoord (flipAt i x) j =
      1 - (if j = i then (2 : ℝ) else 0) := by
    by_cases hj : j = i
    · subst j
      cases hx : x i <;> norm_num [cubeCoord, flipAt, hx]
    · cases hx : x j <;> norm_num [cubeCoord, flipAt, hj, hx]
  simp [bwnOverlap, bwnMean, h, Finset.sum_sub_distrib, sub_div,
    (by exact_mod_cast hk.ne' : (k : ℝ) ≠ 0)]

private theorem bwn_point (a b : ℝ) :
    vcG a * vcG a ≤ bucketPairHit a b ∧
    |vcG a - vcG b| = bucketPairHit a b - vcG a * vcG b := by
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;>
    by_cases sa : 0 ≤ a <;> by_cases sb : 0 ≤ b <;>
    norm_num [vcG, bucketPairHit, thresholdSign, ha, hb, sa, sb]

theorem signedBucket_noiseExtraction {n k : ℕ} (hk : 2 ≤ k)
    (p : MvPolynomial (Fin n) ℝ) (hp : IsMultilinear p) :
    let g := fun x => vcG (polynomialValue p x)
    0 < bucketNoiseSpectrum g 1 →
    ∃ q : MvPolynomial (Fin k) ℝ, IsMultilinear q ∧ q.totalDegree ≤ p.totalDegree ∧
      (k : ℝ) * (1 - bucketNoiseSpectrum g (1 - 2 / (k : ℝ)) / bucketNoiseSpectrum g 1) ≤
        2 * averageSensitivity (polynomialThreshold q) := by
  classical
  let g := fun x => vcG (polynomialValue p x)
  let r : ℝ := 1 - 2 / (k : ℝ)
  let ρ := bucketNoiseSpectrum g 1
  let c := bucketNoiseSpectrum g r
  change 0 < ρ → ∃ q : MvPolynomial (Fin k) ℝ, IsMultilinear q ∧
    q.totalDegree ≤ p.totalDegree ∧ (k : ℝ) * (1 - c / ρ) ≤
      2 * averageSensitivity (polynomialThreshold q)
  intro hρ
  have hk0 : 0 < k := by omega
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hr : 0 ≤ r := sub_nonneg.mpr ((div_le_iff₀ hkR).mpr (by simpa using hk2))
  have hc : 0 ≤ c :=
    Finset.sum_nonneg fun m _ => mul_nonneg (sq_nonneg _) (pow_nonneg hr _)
  let U := Fin n → Fin k × Bool
  letI : NeZero k := ⟨hk0.ne'⟩
  let N : ℝ := Fintype.card U
  have hN : 0 < N := by
    dsimp only [N]
    exact_mod_cast (Fintype.card_pos (α := U))
  let v (u : U) (x : Cube k) := polynomialValue p (bwnVertex u x)
  have bound (e : Fin k × Cube k) :
      1 - c / ρ ≤ (∑ u : U, |vcG (v u e.2) - vcG (v u (flipAt e.1 e.2))|) /
        (∑ u : U, bucketPairHit (v u e.2) (v u (flipAt e.1 e.2))) := by
    let x := e.2
    let y := flipAt e.1 e.2
    let H := ∑ u : U, bucketPairHit (v u x) (v u y)
    have hself : (∑ u : U, vcG (v u x) * vcG (v u x)) = ρ * N := by
      have h := bwn_kernel hk0 g x x
      rw [bwn_self hk0] at h
      change (∑ u : U, vcG (v u x) * vcG (v u x)) / N = ρ at h
      calc
        _ = ((∑ u : U, vcG (v u x) * vcG (v u x)) / N) * N :=
          (div_mul_cancel₀ _ hN.ne').symm
        _ = _ := congrArg (fun z : ℝ => z * N) h
    have hcross : (∑ u : U, vcG (v u x) * vcG (v u y)) = c * N := by
      have h := bwn_kernel hk0 g e.2 (flipAt e.1 e.2)
      rw [bwn_edge hk0] at h
      change (∑ u : U, vcG (v u x) * vcG (v u y)) / N = c at h
      calc
        _ = ((∑ u : U, vcG (v u x) * vcG (v u y)) / N) * N :=
          (div_mul_cancel₀ _ hN.ne').symm
        _ = _ := congrArg (fun z : ℝ => z * N) h
    have hH : ρ * N ≤ H := by
      rw [← hself]
      exact Finset.sum_le_sum fun u _ => (bwn_point (v u x) (v u y)).1
    have hnum : (∑ u : U, |vcG (v u x) - vcG (v u y)|) = H - c * N := by
      rw [← hcross]
      exact (Finset.sum_congr rfl fun u _ => (bwn_point (v u x) (v u y)).2).trans
        Finset.sum_sub_distrib
    change 1 - c / ρ ≤ (∑ u : U, |vcG (v u x) - vcG (v u y)|) / H
    rw [hnum]
    apply (le_div_iff₀ ((mul_pos hρ hN).trans_le hH)).mpr
    have h := mul_le_mul_of_nonneg_left hH (div_nonneg hc hρ.le)
    rw [← mul_assoc (c / ρ) ρ N, div_mul_cancel₀ _ hρ.ne'] at h
    linarith only [h]
  obtain ⟨q, hq, hd, hI⟩ := signedBucketExtraction_exists (α := U) p hp
    (fun u i => (u i).1) (fun u i => (u i).2)
  refine ⟨q, hq, hd, ?_⟩
  apply (mul_le_mul_iff_of_pos_right (show (0 : ℝ) < 2^k by positivity)).mp
  calc
    (k : ℝ) * (1 - c / ρ) * 2^k = ∑ _e : Fin k × Cube k, (1 - c / ρ) := by
      simp [Cube, Fintype.card_fun, Fintype.card_prod] <;> ring
    _ ≤ ∑ e : Fin k × Cube k,
        (∑ u : U, |vcG (v u e.2) - vcG (v u (flipAt e.1 e.2))|) /
        (∑ u : U, bucketPairHit (v u e.2) (v u (flipAt e.1 e.2))) :=
      Finset.sum_le_sum fun e _ => bound e
    _ ≤ (2 * averageSensitivity (polynomialThreshold q)) * 2^k := by
      simpa only [mul_assoc] using hI

noncomputable def bucketWalshTail {n : ℕ} (g : Cube n → ℝ) (j : ℕ) : ℝ :=
  ∑ m ∈ Finset.univ.filter (fun m : Cube n => j ≤ bucketWalshLevel m),
    (bucketWalshCoeff g m)^2

private theorem bwn_tail_gap {n : ℕ} (g : Cube n → ℝ) (r : ℝ) (hr : 0 ≤ r)
    (hr1 : r ≤ 1) (j : ℕ) :
    (1-r^j) * bucketWalshTail g j ≤ bucketNoiseSpectrum g 1 - bucketNoiseSpectrum g r := by
  classical
  unfold bucketWalshTail bucketNoiseSpectrum
  rw [Finset.mul_sum, Finset.sum_filter, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro m _
  simp only [one_pow, mul_one]
  by_cases hm : j ≤ bucketWalshLevel m
  · rw [if_pos hm]
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr hr1 hm)
      (sq_nonneg (bucketWalshCoeff g m))
    linarith only [h]
  · rw [if_neg hm]
    have hpow : r^(bucketWalshLevel m) ≤ 1 := pow_le_one₀ hr hr1
    have h := mul_le_mul_of_nonneg_left hpow (sq_nonneg (bucketWalshCoeff g m))
    linarith only [h]

private theorem bwn_decay (r : ℝ) (hr : 0 ≤ r) (j : ℕ) :
    r^j * (1 + (j : ℝ)*(1-r)) ≤ 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h : r * (1 + ((j : ℝ)+1)*(1-r)) ≤ 1 + (j : ℝ)*(1-r) := by
      nlinarith only [mul_nonneg (show 0 ≤ (j : ℝ)+1 by positivity) (sq_nonneg (1-r))]
    rw [pow_succ, Nat.cast_succ, mul_assoc]
    exact (mul_le_mul_of_nonneg_left h (pow_nonneg hr _)).trans ih

theorem signedBucket_walshTailExtraction {n : ℕ} (j : ℕ) (hj : 0 < j)
    (p : MvPolynomial (Fin n) ℝ) (hp : IsMultilinear p) :
    let g := fun x => vcG (polynomialValue p x)
    0 < bucketNoiseSpectrum g 1 →
    ∃ q : MvPolynomial (Fin (2*j)) ℝ, IsMultilinear q ∧ q.totalDegree ≤ p.totalDegree ∧
      (j : ℝ) * bucketWalshTail g j ≤
        2 * bucketNoiseSpectrum g 1 * averageSensitivity (polynomialThreshold q) := by
  let g := fun x => vcG (polynomialValue p x)
  let ρ := bucketNoiseSpectrum g 1
  let r : ℝ := 1 - 1 / (j : ℝ)
  let c := bucketNoiseSpectrum g r
  change 0 < ρ → ∃ q : MvPolynomial (Fin (2*j)) ℝ, IsMultilinear q ∧
    q.totalDegree ≤ p.totalDegree ∧ (j : ℝ) * bucketWalshTail g j ≤
      2 * ρ * averageSensitivity (polynomialThreshold q)
  intro hρ
  have hjR : (0 : ℝ) < j := by exact_mod_cast hj
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  have hr : 0 ≤ r := sub_nonneg.mpr ((div_le_iff₀ hjR).mpr (by simpa using hj1))
  have hr1 : r ≤ 1 := sub_le_self _ (by positivity)
  have hid : 1 + (j : ℝ)*(1-r) = 2 := by
    dsimp only [r]
    field_simp [hjR.ne'] <;> ring
  have hdec := bwn_decay r hr j
  rw [hid] at hdec
  have ht0 : 0 ≤ bucketWalshTail g j := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have gap : bucketWalshTail g j / 2 ≤ ρ - c := by
    have h := bwn_tail_gap g r hr hr1 j
    change (1-r^j) * bucketWalshTail g j ≤ ρ-c at h
    have h' := mul_nonneg (show 0 ≤ 1/2-r^j by linarith only [hdec]) ht0
    linarith only [h, h']
  obtain ⟨q, hq, hd, hI⟩ := signedBucket_noiseExtraction (k := 2*j) (by omega) p hp hρ
  refine ⟨q, hq, hd, ?_⟩
  have he : 1 - 2 / ((2*j : ℕ) : ℝ) = r := by
    simp only [r, Nat.cast_mul, Nat.cast_ofNat] <;> field_simp [hjR.ne'] <;> ring
  rw [he] at hI
  change ((2*j : ℕ) : ℝ) * (1-c/ρ) ≤ 2 * averageSensitivity (polynomialThreshold q) at hI
  have hI' := mul_le_mul_of_nonneg_right hI hρ.le
  have he' : ((2*j : ℕ) : ℝ) * (1-c/ρ) * ρ = 2*(j : ℝ)*(ρ-c) := by
    simp only [Nat.cast_mul, Nat.cast_ofNat] <;> field_simp [hρ.ne'] <;> ring
  rw [he'] at hI'
  linarith only [mul_le_mul_of_nonneg_left gap hjR.le, hI']

private theorem sbp_dimension_bound {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (hp : IsMultilinear p) : p.totalDegree ≤ n := by
  classical
  change p.support.sup (fun e => e.sum fun _ v => v) ≤ n
  apply Finset.sup_le
  intro m hm
  change (∑ i ∈ m.support, m i) ≤ n
  calc
    _ ≤ ∑ _i ∈ m.support, (1 : ℕ) := Finset.sum_le_sum fun i _ => hp m hm i
    _ = m.support.card := by simp
    _ ≤ n := by simpa using (Finset.card_le_card (Finset.subset_univ m.support))

/-- The witness-search obligation involves just one ternary polynomial and one
Walsh cutoff for each proposed constant. Its ambient dimension is unrestricted. -/
theorem notP_of_unbounded_ternaryWalshTail
    (hw : ∀ K : ℝ, 0 ≤ K → ∃ n d j : ℕ, 1 ≤ d ∧ 0 < j ∧
      ∃ p : MvPolynomial (Fin n) ℝ, IsMultilinear p ∧ p.totalDegree ≤ d ∧
        let g := fun x => vcG (polynomialValue p x)
        0 < bucketNoiseSpectrum g 1 ∧
        K * (d : ℝ) * bucketNoiseSpectrum g 1 <
          Real.sqrt (j : ℝ) * bucketWalshTail g j) : ¬ P := by
  rintro ⟨C, hC⟩
  let K : ℝ := 2 * Real.sqrt 2 * max C 0
  have hK : 0 ≤ K :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (le_max_right C 0)
  obtain ⟨n, d, j, hd, hj, p, hp, hdeg, hw'⟩ := hw K hK
  let g := fun x => vcG (polynomialValue p x)
  let ρ := bucketNoiseSpectrum g 1
  change 0 < ρ ∧ K * (d : ℝ) * ρ < Real.sqrt (j : ℝ) * bucketWalshTail g j at hw'
  obtain ⟨q, hq, hqd, htail⟩ := signedBucket_walshTailExtraction j hj p hp hw'.1
  have hsmall : q.totalDegree ≤ min d (2*j) :=
    le_min (hqd.trans hdeg) (sbp_dimension_bound q hq)
  have hI := hC (2*j) (min d (2*j)) (by omega) (by omega) (min_le_right _ _) q hq hsmall
  have hcoeff : C * ((min d (2*j) : ℕ) : ℝ) ≤ max C 0 * (d : ℝ) :=
    (mul_le_mul_of_nonneg_right (le_max_left C 0) (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast min_le_left d (2*j)) (le_max_right C 0))
  have hI' := hI.trans (mul_le_mul_of_nonneg_right hcoeff (Real.sqrt_nonneg _))
  have hs : Real.sqrt ((2*j : ℕ) : ℝ) = Real.sqrt 2 * Real.sqrt (j : ℝ) := by
    simp only [Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hjR : (0 : ℝ) < j := by exact_mod_cast hj
  have hlast : (j : ℝ) * bucketWalshTail g j ≤ K * (d : ℝ) * ρ * Real.sqrt (j : ℝ) := by
    calc
      _ ≤ 2 * ρ * averageSensitivity (polynomialThreshold q) := htail
      _ ≤ 2 * ρ * (max C 0 * (d : ℝ) * Real.sqrt ((2*j : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hI' (mul_nonneg (by norm_num) hw'.1.le)
      _ = _ := by rw [hs]; dsimp only [K]; ring
  have hgt := mul_lt_mul_of_pos_right hw'.2 (Real.sqrt_pos.mpr hjR)
  have he : Real.sqrt (j : ℝ) * bucketWalshTail g j * Real.sqrt (j : ℝ) =
      (j : ℝ) * bucketWalshTail g j := by
    calc
      _ = (Real.sqrt (j : ℝ))^2 * bucketWalshTail g j := by ring
      _ = _ := by rw [Real.sq_sqrt hjR.le]
  rw [he] at hgt
  exact (not_lt_of_ge hlast) hgt
```
