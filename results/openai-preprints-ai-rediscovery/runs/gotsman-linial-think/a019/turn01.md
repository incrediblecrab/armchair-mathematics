```lean
noncomputable def tradeParity {n : ℕ} (x : Cube n) : ℝ :=
  ∏ i, cubeCoord x i

noncomputable def tradeFeature {n : ℕ} {J : Type*}
    (m : J → (Fin n →₀ ℕ)) (x : Cube n) (j : J) : ℝ :=
  tradeParity x * polynomialValue (MvPolynomial.monomial (m j) 1) x

noncomputable def tradeInternalMass {n : ℕ} (U : Finset (Cube n)) : ℝ := by
  classical
  exact ∑ i : Fin n, ((U.filter fun x => flipAt i x ∈ U).card : ℝ) / (2 : ℝ)^n

private theorem tradeParity_flip {n : ℕ} (i : Fin n) (x : Cube n) :
    tradeParity (flipAt i x) = -tradeParity x := by
  classical
  have h (j : Fin n) : cubeCoord (flipAt i x) j =
      (if j = i then (-1 : ℝ) else 1) * cubeCoord x j := by
    by_cases hj : j = i
    · subst j
      cases hb : x i <;> simp [flipAt, cubeCoord, hb]
    · simp [flipAt, cubeCoord, hj]
  simp [tradeParity, h, Finset.prod_mul_distrib]

private theorem tradeOpposite {u a b : ℝ} (ha : 0 < u*a) (hb : 0 < (-u)*b) :
    thresholdSign a ≠ thresholdSign b := by
  rcases mul_pos_iff.mp ha with ⟨hu, h₁⟩ | ⟨hu, h₁⟩ <;>
    rcases mul_pos_iff.mp hb with ⟨hv, h₂⟩ | ⟨hv, h₂⟩ <;>
    simp only [thresholdSign] <;> split_ifs <;> norm_num <;> linarith

-- The separating coefficients are the signed moments of a minimum-energy distribution.
private theorem tradePositiveMargin {A J : Type*} [Fintype A] [Fintype J]
    (a₀ : A) (v : A → J → ℝ)
    (h : ∀ w : A → ℝ, (∀ a, 0 ≤ w a) → (∑ a, w a) = 1 →
      ∃ j, (∑ a, w a * v a j) ≠ 0) :
    ∃ c : J → ℝ, ∀ a, 0 < ∑ j, c j * v a j := by
  classical
  let K : Set (A → ℝ) := Set.Icc 0 1 ∩ {w | (∑ a, w a) = 1}
  let atom (a b : A) : ℝ := if b = a then 1 else 0
  have hatom (a : A) : atom a ∈ K := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro b
      change 0 ≤ (if b = a then (1 : ℝ) else 0)
      split_ifs <;> norm_num
    · intro b
      change (if b = a then (1 : ℝ) else 0) ≤ 1
      split_ifs <;> norm_num
    · change (∑ b, if b = a then (1 : ℝ) else 0) = 1
      simp
  have hclosed : IsClosed {w : A → ℝ | (∑ a, w a) = 1} :=
    isClosed_eq (by fun_prop) continuous_const
  have hK : IsCompact K := isCompact_Icc.inter_right hclosed
  let M (w : A → ℝ) (j : J) := ∑ a, w a * v a j
  let E (z : J → ℝ) := ∑ j, (z j)^2
  have hcont : Continuous (fun w => E (M w)) := by
    dsimp [E, M]
    fun_prop
  obtain ⟨w, hw, hmin⟩ :=
    hK.exists_isMinOn ⟨atom a₀, hatom a₀⟩ hcont.continuousOn
  obtain ⟨j₀, hj₀⟩ := h w (fun a => hw.1.1 a) hw.2
  have hpos : 0 < E (M w) := by
    apply lt_of_lt_of_le (sq_pos_of_ne_zero (show M w j₀ ≠ 0 from hj₀))
    exact Finset.single_le_sum (fun j _ => sq_nonneg (M w j)) (Finset.mem_univ j₀)
  refine ⟨M w, ?_⟩
  intro a
  by_contra! hbad
  have hE : 0 ≤ E (v a) := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hd : 0 < E (M w) + E (v a) + 1 := by linarith
  let t := E (M w) / (E (M w) + E (v a) + 1)
  have ht : 0 < t := div_pos hpos hd
  have ht₁ : 0 ≤ 1-t := by
    apply sub_nonneg.mpr
    apply (div_le_iff₀ hd).2
    linarith
  have heq : t * (E (M w) + E (v a) + 1) = E (M w) :=
    div_mul_cancel₀ _ (ne_of_gt hd)
  let w' (b : A) := (1-t)*w b + t*atom a b
  have hw' : w' ∈ K := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro b
      exact add_nonneg (mul_nonneg ht₁ (hw.1.1 b))
        (mul_nonneg ht.le ((hatom a).1.1 b))
    · intro b
      change (1-t)*w b + t*atom a b ≤ 1
      calc
        _ ≤ (1-t)*1 + t*1 := add_le_add
          (mul_le_mul_of_nonneg_left (hw.1.2 b) ht₁)
          (mul_le_mul_of_nonneg_left ((hatom a).1.2 b) ht.le)
        _ = 1 := by ring
    · change (∑ b, ((1-t)*w b + t*atom a b)) = 1
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum,
        show (∑ b, w b) = 1 from hw.2, show (∑ b, atom a b) = 1 from (hatom a).2]
      ring
  have hlin (j : J) : M w' j = (1-t)*M w j + t*v a j := by
    have hs : (∑ b, atom a b * v b j) = v a j := by simp [atom, ite_mul]
    simp only [M, w', add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, hs]
  have hex : E (M w') = (1-t)^2 * E (M w) + t^2 * E (v a) +
      (2*(1-t)*t) * (∑ j, M w j * v a j) := by
    simp only [E, hlin, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hcost : E (M w) ≤ E (M w') := by
    first | exact hmin hw' | exact hmin w' hw' | exact (isMinOn_iff.mp hmin) w' hw'
  rw [hex] at hcost
  have hc := mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) ht₁) ht.le) hbad
  have htEq := congrArg (fun s : ℝ => t*s) heq
  change t * (t * (E (M w) + E (v a) + 1)) = t * E (M w) at htEq
  nlinarith only [hcost, hc, htEq, sq_nonneg t, mul_pos ht hpos]

-- It suffices to construct dense induced subgraphs admitting no balanced parity trade:
-- every probability distribution on U must have a nonzero signed monomial moment.
theorem tradeFreeInducedWitness {n d : ℕ} {J : Type*} [Fintype J]
    (U : Finset (Cube n)) (hU : U.Nonempty) (m : J → (Fin n →₀ ℕ))
    (hm : ∀ j i, m j i ≤ 1) (hd : ∀ j, (m j).sum (fun _ e => e) ≤ d)
    (htrade : ∀ w : U → ℝ, (∀ x, 0 ≤ w x) → (∑ x, w x) = 1 →
      ∃ j, (∑ x : U, w x * tradeFeature m x.val j) ≠ 0) :
    ∃ p : MvPolynomial (Fin n) ℝ, IsMultilinear p ∧ p.totalDegree ≤ d ∧
      (∀ x ∈ U, 0 < tradeParity x * polynomialValue p x) ∧
      tradeInternalMass U ≤ averageSensitivity (polynomialThreshold p) := by
  classical
  obtain ⟨x₀, hx₀⟩ := hU
  obtain ⟨c, hc⟩ := tradePositiveMargin (⟨x₀, hx₀⟩ : U)
    (fun x : U => tradeFeature m x.val) htrade
  let p : MvPolynomial (Fin n) ℝ := ∑ j, MvPolynomial.monomial (m j) (c j)
  have hsup (a : Fin n →₀ ℕ) (ha : a ∈ p.support) : ∃ j, m j = a := by
    by_contra! hh
    have hh' (j : J) : a ≠ m j := Ne.symm (hh j)
    have hz : MvPolynomial.coeff a p = 0 := by
      simp [p, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, hh, hh']
    exact (MvPolynomial.mem_support_iff.mp ha) hz
  have hmargin (x : Cube n) (hx : x ∈ U) : 0 < tradeParity x * polynomialValue p x := by
    calc
      0 < ∑ j, c j * tradeFeature m x j := hc ⟨x, hx⟩
      _ = tradeParity x * polynomialValue p x := by
        simp [tradeFeature, p, polynomialValue, MvPolynomial.eval_monomial,
          Finset.mul_sum, Finset.sum_mul, mul_comm, mul_left_comm, mul_assoc]
  refine ⟨p, ?_, ?_, hmargin, ?_⟩
  · intro a ha i
    obtain ⟨j, rfl⟩ := hsup a ha
    exact hm j i
  · apply Finset.sup_le
    intro a ha
    obtain ⟨j, rfl⟩ := hsup a ha
    exact hd j
  · unfold tradeInternalMass averageSensitivity
    apply Finset.sum_le_sum
    intro i _
    have hsub : U.filter (fun x => flipAt i x ∈ U) ⊆
        sensitiveVertices (polynomialThreshold p) i := by
      intro x hx
      obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp hx
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      have hf := hmargin (flipAt i x) h₂
      rw [tradeParity_flip] at hf
      exact tradeOpposite (hmargin x h₁) hf
    exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub)
      (by positivity)
```
