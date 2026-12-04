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

/-- Each directed edge receives the mean ternary separation conditional on at
least one endpoint being active. One polynomial attains the sum of those
conditional scores, even when the conditioning masses differ across edges. -/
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
```
