```lean
/- The dual obstruction to a Gram witness is a single probability distribution
on the proposed edges. The distribution has to make the edge correlation
nonnegative for *every* admissible polynomial, not just for monomials. -/

private theorem egPositivePart (s t : ℝ) :
    (max 0 (s+t))^2 ≤ (max 0 s)^2 + 2 * max 0 s * t + t^2 := by
  by_cases hs : 0 ≤ s
  · rw [max_eq_right hs]
    by_cases h : 0 ≤ s+t
    · rw [max_eq_right h]
      linarith
    · rw [max_eq_left (not_le.mp h).le]
      nlinarith only [sq_nonneg (s+t)]
  · rw [max_eq_left (not_le.mp hs).le]
    by_cases h : 0 ≤ s+t
    · rw [max_eq_right h]
      have hh : (s+t)^2 ≤ t^2 :=
        pow_le_pow_left₀ h (by linarith only [not_le.mp hs]) 2
      simpa using hh
    · rw [max_eq_left (not_le.mp h).le]
      nlinarith only [sq_nonneg t]

private theorem egFiniteFrame {E J : Type*} [Fintype E] [Nonempty E]
    (A : J → E → ℝ)
    (test : ∀ w : E → ℝ, (∀ e, 0 ≤ w e) → (∑ e, w e) = 1 →
      ∃ j, (∑ e, w e * A j e) < 0) :
    ∃ (S : Finset J) (b : J → ℝ), ∀ e, (∑ j ∈ S, (b j)^2 * A j e) < 0 := by
  classical
  let W : Set (E → ℝ) := Set.Icc (fun _ => 0) (fun _ => 1) ∩
    {w | (∑ e, w e) = 1}
  have hcompact : IsCompact W := by
    have hc : IsClosed {w : E → ℝ | (∑ e, w e) = 1} :=
      isClosed_eq (by fun_prop) continuous_const
    have hbox : IsCompact (Set.Icc (fun _ : E => (0:ℝ)) (fun _ => 1)) := isCompact_Icc
    exact hbox.of_isClosed_subset (isClosed_Icc.inter hc) Set.inter_subset_left
  let atom (e k : E) : ℝ := if k = e then 1 else 0
  have hatom (e : E) : atom e ∈ W := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro k
      change 0 ≤ if k = e then (1:ℝ) else 0
      split_ifs <;> norm_num
    · intro k
      change (if k = e then (1:ℝ) else 0) ≤ 1
      split_ifs <;> norm_num
    · change (∑ k, if k = e then (1:ℝ) else 0) = 1
      simp
  let μ (w : E → ℝ) (j : J) := ∑ e, w e * A j e
  let U (j : J) : Set (E → ℝ) := {w | μ w j < 0}
  have hopen (j : J) : IsOpen (U j) := by
    have hc : Continuous (fun w : E → ℝ => μ w j) := by
      dsimp [μ]
      fun_prop
    exact isOpen_lt hc continuous_const
  have hcover : W ⊆ ⋃ j, U j := by
    intro w hw
    obtain ⟨j,hj⟩ := test w (fun e => hw.1.1 e) hw.2
    exact Set.mem_iUnion.mpr ⟨j,hj⟩
  obtain ⟨S,hS⟩ := hcompact.elim_finite_subcover U hopen hcover
  let F (w : E → ℝ) := ∑ j ∈ S, (max 0 (-μ w j))^2
  have hF : Continuous F := by
    dsimp [F, μ]
    fun_prop
  have hne : W.Nonempty := ⟨_, hatom (Classical.arbitrary E)⟩
  obtain ⟨w,hw,hmin⟩ := hcompact.exists_isMinOn hne hF.continuousOn
  have hw1 : (∑ k, w k) = 1 := hw.2
  let L (j : J) := max 0 (-μ w j)
  have hpos : 0 < F w := by
    have hh : ∃ j ∈ S, μ w j < 0 := by simpa [U] using hS hw
    obtain ⟨j,hj,hneg⟩ := hh
    have hl : 0 < L j := (neg_pos.mpr hneg).trans_le (le_max_right _ _)
    exact (pow_pos hl 2).trans_le
      (Finset.single_le_sum (fun k _ => sq_nonneg (L k)) hj)
  have hbase : (∑ j ∈ S, L j * μ w j) = -F w := calc
    _ = ∑ j ∈ S, -(L j)^2 := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : 0 ≤ -μ w j
      · simp only [L, max_eq_right h]
        ring
      · simp [L, max_eq_left (not_le.mp h).le]
    _ = _ := by rw [Finset.sum_neg_distrib]; rfl
  have cert (e : E) : (∑ j ∈ S, L j * A j e) < 0 := by
    let D (j : J) := μ w j - A j e
    let B := 2 * ∑ j ∈ S, L j * D j
    let Q := ∑ j ∈ S, (D j)^2
    have hQ : 0 ≤ Q := Finset.sum_nonneg fun j _ => sq_nonneg (D j)
    have progress (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) : 0 ≤ t*B + t^2*Q := by
      let v (k : E) := (1-t)*w k + t*atom e k
      have hv : v ∈ W := by
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · intro k
          exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht') (hw.1.1 k))
            (mul_nonneg ht ((hatom e).1.1 k))
        · intro k
          change (1-t)*w k + t*atom e k ≤ 1
          linarith only [mul_le_mul_of_nonneg_left (hw.1.2 k) (sub_nonneg.mpr ht'),
            mul_le_mul_of_nonneg_left ((hatom e).1.2 k) ht]
        · have hδ : (∑ k, atom e k) = 1 := (hatom e).2
          change (∑ k, ((1-t)*w k + t*atom e k)) = 1
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hw1, hδ]
          ring
      have hμ (j : J) : -μ v j = -μ w j + t * D j := by
        have hδ : (∑ k, atom e k * A j k) = A j e := by simp [atom, ite_mul]
        simp only [μ, v, D, add_mul, mul_assoc, Finset.sum_add_distrib,
          ← Finset.mul_sum, hδ]
        ring
      have each (j : J) : (max 0 (-μ v j))^2 ≤
          (L j)^2 + (t*2)*(L j*D j) + t^2*(D j)^2 := by
        rw [hμ]
        calc
          _ ≤ (L j)^2 + 2*L j*(t*D j) + (t*D j)^2 :=
            egPositivePart (-μ w j) (t*D j)
          _ = _ := by ring
      have hupper : F v ≤ F w + t*B + t^2*Q := calc
        _ ≤ ∑ j ∈ S, ((L j)^2 + (t*2)*(L j*D j) + t^2*(D j)^2) :=
          Finset.sum_le_sum fun j _ => each j
        _ = _ := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, F, L, B, Q]
          ring
      have hlower : F w ≤ F v := by
        first | exact hmin hv | exact hmin v hv
      linarith only [hupper,hlower]
    have hB : 0 ≤ B := by
      by_contra! h
      let t := min 1 ((-B)/(Q+1))
      have hd : 0 < Q+1 := by linarith only [hQ]
      have ht : 0 < t := lt_min zero_lt_one (div_pos (neg_pos.mpr h) hd)
      have hs : t*(Q+1) ≤ -B := (le_div_iff₀ hd).mp (min_le_right _ _)
      have hp := progress t ht.le (min_le_left _ _)
      have hcoef : B+t*Q < 0 := by nlinarith only [ht,hs]
      nlinarith only [hp,mul_neg_of_pos_of_neg ht hcoef]
    have hs : 0 ≤ 2*((∑ j ∈ S, L j * μ w j) - ∑ j ∈ S, L j * A j e) := by
      simpa only [B, D, mul_sub, Finset.sum_sub_distrib] using hB
    rw [hbase] at hs
    linarith only [hs,hpos]
  refine ⟨S, fun j => Real.sqrt (L j), ?_⟩
  have hsqrt (j : J) : (Real.sqrt (L j))^2 = L j := Real.sq_sqrt (le_max_left _ _)
  intro e
  simpa only [hsqrt] using cert e

theorem edgeGramDual {n d : ℕ} {E : Type*} [Fintype E] [Nonempty E]
    (x : E → Cube n) (i : E → Fin n) :
    (∃ (S : Finset {p : MvPolynomial (Fin n) ℝ // IsMultilinear p ∧ p.totalDegree ≤ d})
       (b : {p : MvPolynomial (Fin n) ℝ // IsMultilinear p ∧ p.totalDegree ≤ d} → ℝ),
       ∀ e, (∑ p ∈ S, (b p * polynomialValue p.1 (x e)) *
         (b p * polynomialValue p.1 (flipAt (i e) (x e)))) < 0) ↔
    (∀ w : E → ℝ, (∀ e, 0 ≤ w e) → (∑ e, w e) = 1 →
       ∃ p : MvPolynomial (Fin n) ℝ, IsMultilinear p ∧ p.totalDegree ≤ d ∧
         (∑ e, w e * (polynomialValue p (x e) *
           polynomialValue p (flipAt (i e) (x e)))) < 0) := by
  classical
  let J := {p : MvPolynomial (Fin n) ℝ // IsMultilinear p ∧ p.totalDegree ≤ d}
  let A (p : J) (e : E) := polynomialValue p.1 (x e) *
    polynomialValue p.1 (flipAt (i e) (x e))
  have factor (b : J → ℝ) (p : J) (e : E) :
      (b p * polynomialValue p.1 (x e)) *
        (b p * polynomialValue p.1 (flipAt (i e) (x e))) = (b p)^2 * A p e := by
    dsimp only [A]
    ring
  constructor
  · rintro ⟨S,b,hcut⟩ w hw hw1
    by_contra hn
    have hμ (p : J) : 0 ≤ ∑ e, w e * A p e := by
      by_contra! h
      exact hn ⟨p.1,p.2.1,p.2.2,h⟩
    let Z (e : E) := ∑ p ∈ S, (b p)^2 * A p e
    have hZ (e : E) : Z e < 0 := by simpa only [Z,factor] using hcut e
    obtain ⟨k,_,hk⟩ := Finset.exists_max_image (Finset.univ : Finset E) Z Finset.univ_nonempty
    have hneg : (∑ e, w e * Z e) < 0 := calc
      _ ≤ ∑ e, w e * Z k := Finset.sum_le_sum fun e he =>
        mul_le_mul_of_nonneg_left (hk e he) (hw e)
      _ = Z k := by rw [← Finset.sum_mul,hw1,one_mul]
      _ < 0 := hZ k
    have hs : (∑ e, w e * Z e) = ∑ p ∈ S, (b p)^2 * ∑ e, w e * A p e := calc
      _ = ∑ e, ∑ p ∈ S, (b p)^2 * (w e * A p e) := by
        simp only [Z,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro e _
        exact Finset.sum_congr rfl fun p _ => mul_left_comm _ _ _
      _ = _ := by simp only [Finset.mul_sum]; exact Finset.sum_comm
    rw [hs] at hneg
    exact (not_lt_of_ge (Finset.sum_nonneg fun p _ =>
      mul_nonneg (sq_nonneg (b p)) (hμ p))) hneg
  · intro test
    have htest (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) (hw1 : (∑ e, w e) = 1) :
        ∃ p : J, (∑ e, w e * A p e) < 0 := by
      obtain ⟨p,hm,hd,h⟩ := test w hw hw1
      exact ⟨⟨p,hm,hd⟩,h⟩
    obtain ⟨S,b,h⟩ := egFiniteFrame A htest
    exact ⟨S,b,fun e => by simpa only [factor] using h e⟩
```
