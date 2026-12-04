```lean
noncomputable section

private def vamosMarkedTriples : Finset (Finset (Fin 7)) :=
  ((Finset.univ : Finset (Fin 7)).powersetCard 3).filter fun S =>
    S ≠ {0, 1, 2} ∧ S ≠ {0, 3, 4} ∧ S ≠ {0, 5, 6}

private def vamosUnmarkedQuads : Finset (Finset (Fin 7)) :=
  ((Finset.univ : Finset (Fin 7)).powersetCard 4).filter fun S =>
    S ≠ {1, 2, 3, 4} ∧ S ≠ {1, 2, 5, 6}

def vamosEight : MvPolynomial (Option (Fin 7)) ℝ :=
  (∑ S ∈ vamosUnmarkedQuads, ∏ i ∈ S, MvPolynomial.X (some i)) +
    MvPolynomial.X none * (∑ S ∈ vamosMarkedTriples, ∏ i ∈ S, MvPolynomial.X (some i))

def vamosMarkedPoint (y : Fin 7 → ℝ) (s : ℝ) : Option (Fin 7) → ℝ
  | none => s
  | some i => y i

private def vamosSum (D : Finset (Finset (Fin 7))) (y : Fin 7 → ℝ) : ℝ :=
  ∑ S ∈ D, ∏ i ∈ S, y i

def vamosSlope := vamosSum vamosMarkedTriples
def vamosIntercept := vamosSum vamosUnmarkedQuads

private theorem vamos_cardA (S) (hS : S ∈ vamosMarkedTriples) : S.card = 3 :=
  (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2

private theorem vamos_cardB (S) (hS : S ∈ vamosUnmarkedQuads) : S.card = 4 :=
  (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2

private theorem vamos_scale (D : Finset (Finset (Fin 7))) (k : ℕ)
    (hk : ∀ S ∈ D, S.card = k) (c : ℝ) (y : Fin 7 → ℝ) :
    vamosSum D (fun i => c * y i) = c ^ k * vamosSum D y := by
  simp only [vamosSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S hS
  simp [Finset.prod_mul_distrib, hk S hS]

private theorem vamos_sum_pos (D : Finset (Finset (Fin 7))) (hD : D.Nonempty)
    (y : Fin 7 → ℝ) (hy : ∀ i, 0 < y i) : 0 < vamosSum D y :=
  Finset.sum_pos (fun _ _ => Finset.prod_pos fun i _ => hy i) hD

private theorem vamos_pos (y : Fin 7 → ℝ) (hy : ∀ i, 0 < y i) :
    0 < vamosSlope y ∧ 0 < vamosIntercept y := by
  constructor
  · exact vamos_sum_pos _ ⟨{1, 2, 3}, by decide⟩ y hy
  · exact vamos_sum_pos _ ⟨{0, 1, 2, 3}, by decide⟩ y hy

private theorem vamos_mono (D : Finset (Finset (Fin 7))) (y z : Fin 7 → ℝ)
    (hy : ∀ i, 0 ≤ y i) (hle : ∀ i, y i ≤ z i) : vamosSum D y ≤ vamosSum D z := by
  have hprod (S : Finset (Fin 7)) : (∏ i ∈ S, y i) ≤ ∏ i ∈ S, z i := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert i S hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi]
      exact mul_le_mul (hle i) ih (Finset.prod_nonneg fun j _ => hy j) ((hy i).trans (hle i))
  exact Finset.sum_le_sum fun S _ => hprod S

private theorem vamos_eval_marked (y : Fin 7 → ℝ) (s : ℝ) :
    MvPolynomial.eval (vamosMarkedPoint y s) vamosEight =
      vamosIntercept y + s * vamosSlope y := by
  simp [vamosEight, vamosIntercept, vamosSlope, vamosSum, vamosMarkedPoint]

private theorem vamos_real_line {ι : Type} (p : MvPolynomial ι ℝ) (x : ι → ℝ) (t : ℝ) :
    Polynomial.aeval (t : ℂ) (linePolynomial p (fun _ => 1) x) =
      ((MvPolynomial.eval (fun i => t - x i) p : ℝ) : ℂ) := by
  unfold linePolynomial
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [MvPolynomial.eval₂_add, map_add, Complex.ofReal_add, hp, hq]
  | mul_X p i hp =>
    simp [MvPolynomial.eval₂_mul] at hp ⊢ <;> first | exact Or.inl hp | exact hp

theorem vamos_marked_line (y : Fin 7 → ℝ) (s r : ℝ) :
    Polynomial.aeval ((-r : ℝ) : ℂ)
        (linePolynomial vamosEight (fun _ => 1) (vamosMarkedPoint y s)) =
      ((vamosIntercept (fun i => y i + r) +
        (s + r) * vamosSlope (fun i => y i + r) : ℝ) : ℂ) := by
  rw [vamos_real_line]
  apply congrArg (fun v : ℝ => (v : ℂ))
  have he : (fun i => -r - vamosMarkedPoint y s i) =
      vamosMarkedPoint (fun i => (-1) * (y i + r)) ((-1) * (s + r)) := by
    funext i
    cases i <;> simp [vamosMarkedPoint] <;> ring
  rw [he, vamos_eval_marked]
  unfold vamosIntercept vamosSlope
  rw [vamos_scale _ 4 vamos_cardB, vamos_scale _ 3 vamos_cardA]
  ring

private theorem vamos_ratio_shift (y : Fin 7 → ℝ)
    (hy : ∀ i, 1 ≤ y i ∧ y i ≤ 4 / 3) (r : ℝ) (hr : 0 ≤ r) :
    vamosIntercept y * vamosSlope (fun i => y i + r) ≤
      vamosIntercept (fun i => y i + r) * vamosSlope y := by
  have hp := vamos_pos y (fun i => lt_of_lt_of_le zero_lt_one (hy i).1)
  have hlo : (1 + 3*r/4)^4 * vamosIntercept y ≤ vamosIntercept (fun i => y i + r) := by
    unfold vamosIntercept
    rw [← vamos_scale _ 4 vamos_cardB]
    apply vamos_mono
    · intro i
      exact mul_nonneg (by positivity) (zero_le_one.trans (hy i).1)
    · intro i
      nlinarith only [mul_nonneg hr (sub_nonneg.mpr (hy i).2)]
  have hhi : vamosSlope (fun i => y i + r) ≤ (1+r)^3 * vamosSlope y := by
    unfold vamosSlope
    rw [← vamos_scale _ 3 vamos_cardA]
    apply vamos_mono
    · intro i
      exact add_nonneg (zero_le_one.trans (hy i).1) hr
    · intro i
      nlinarith only [mul_nonneg hr (sub_nonneg.mpr (hy i).1)]
  have hpow : (1+r)^3 ≤ (1+3*r/4)^4 := by
    nlinarith only [sq_nonneg r, pow_nonneg hr 3, pow_nonneg hr 4]
  calc
    _ ≤ vamosIntercept y * ((1+r)^3 * vamosSlope y) :=
      mul_le_mul_of_nonneg_left hhi hp.2.le
    _ = ((1+r)^3 * vamosIntercept y) * vamosSlope y := by ring
    _ ≤ ((1+3*r/4)^4 * vamosIntercept y) * vamosSlope y :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow hp.2.le) hp.1.le
    _ ≤ _ := mul_le_mul_of_nonneg_right hlo hp.1.le

theorem vamos_marked_cone_section
    (hH : IsHyperbolic vamosEight (fun _ => 1))
    (y : Fin 7 → ℝ) (hy : ∀ i, 1 ≤ y i ∧ y i ≤ 4 / 3) (s : ℝ) :
    vamosMarkedPoint y s ∈ hyperbolicityCone vamosEight (fun _ => 1) ↔
      -vamosIntercept y / vamosSlope y ≤ s := by
  let F (r : ℝ) := vamosIntercept (fun i => y i + r) +
    (s + r) * vamosSlope (fun i => y i + r)
  have hp := vamos_pos y (fun i => lt_of_lt_of_le zero_lt_one (hy i).1)
  have hpr (r : ℝ) (hr : 0 ≤ r) := vamos_pos (fun i => y i + r)
    (fun i => add_pos_of_pos_of_nonneg (lt_of_lt_of_le zero_lt_one (hy i).1) hr)
  have hline (r : ℝ) : Polynomial.aeval ((-r : ℝ) : ℂ)
      (linePolynomial vamosEight (fun _ => 1) (vamosMarkedPoint y s)) = (F r : ℂ) :=
    vamos_marked_line y s r
  rw [div_le_iff₀ hp.1]
  constructor
  · intro hK
    by_contra! hlow
    have hF0 : F 0 < 0 := by
      simpa only [F, add_zero] using
        (show vamosIntercept y + s * vamosSlope y < 0 by linarith)
    let R := |s| + 1
    have hR : 0 ≤ R := by dsimp [R]; positivity
    have hSR : 0 ≤ s + R := by dsimp [R]; linarith [neg_abs_le s]
    have hFR : 0 < F R := add_pos_of_pos_of_nonneg (hpr R hR).2
      (mul_nonneg hSR (hpr R hR).1.le)
    have hc : Continuous F := by
      unfold F vamosIntercept vamosSlope vamosSum
      fun_prop
    have hval : (0 : ℝ) ∈ F '' Set.Icc 0 R :=
      intermediate_value_Icc hR hc.continuousOn ⟨hF0.le, hFR.le⟩
    obtain ⟨r, hr, hz⟩ := hval
    have hzero := hline r
    rw [hz, Complex.ofReal_zero] at hzero
    have hn : 0 ≤ -r := by simpa using (hK _ hzero).2
    have he : r = 0 := le_antisymm (by linarith) hr.1
    exact hF0.ne (he ▸ hz)
  · intro hs t ht
    have hi := hH.2.2 _ t ht
    refine ⟨hi, ?_⟩
    by_contra! hneg
    let r := -t.re
    have hr : 0 < r := neg_pos.mpr hneg
    have he : ((-r : ℝ) : ℂ) = t := by
      apply Complex.ext <;> simp [r, hi]
    rw [← he, hline] at ht
    have hz : F r = 0 := by exact_mod_cast ht
    have hcross := vamos_ratio_shift y hy r hr.le
    have h₁ := mul_nonneg (show 0 ≤ vamosIntercept y + s * vamosSlope y by linarith)
      (hpr r hr.le).1.le
    have h₂ := mul_pos hr (mul_pos hp.1 (hpr r hr.le).1)
    have hbad : F r * vamosSlope y = 0 := by rw [hz, zero_mul]
    dsimp only [F] at hbad
    nlinarith only [hbad, hcross, h₁, h₂]

private theorem marked_q_add_null {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : M.IsSymm) {k : Fin n → ℝ} (hk : M.mulVec k = 0) (v : Fin n → ℝ) :
    glueQ M (k + v) = glueQ M v := by
  have hleft (j : Fin n) : ∑ i, k i * M i j = 0 := by
    calc
      _ = ∑ i, M j i * k i := by
        apply Finset.sum_congr rfl
        intro i _
        have hij : M i j = M j i := congrFun (congrFun hM j) i
        rw [hij, mul_comm]
      _ = 0 := congrFun hk j
  rw [glueQ_eq, glueQ_eq, Matrix.mulVec_add, hk, zero_add]
  change (∑ i, (k i + v i) * (M.mulVec v) i) = ∑ i, v i * (M.mulVec v) i
  simp only [add_mul, Finset.sum_add_distrib]
  suffices hh : ∑ i, k i * (M.mulVec v) i = 0 by rw [hh, zero_add]
  change (∑ i, k i * (∑ j, M i j * v j)) = 0
  simp only [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp [← Finset.sum_mul, hleft]

/-- At a one-sided feasibility threshold the mark cannot annihilate the
whole kernel, even when the pencil has a nontrivial common kernel. -/
set_option maxHeartbeats 800000 in
theorem marked_kernel_of_threshold {n : ℕ} (K A : Matrix (Fin n) (Fin n) ℝ)
    (hK : K.PosSemidef) (hA : A.IsSymm)
    (hbad : ∀ δ : ℝ, 0 < δ → ¬ (K + (-δ) • A).PosSemidef) :
    ∃ v : Fin n → ℝ, K.mulVec v = 0 ∧ A.mulVec v ≠ 0 := by
  classical
  by_contra! hall
  let T : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := by
    first | exact K.mulVecLin | exact Matrix.toLin' K
  let V := LinearMap.ker T
  have hV (w : Fin n → ℝ) : w ∈ V ↔ K.mulVec w = 0 := by
    first | rfl | simp [V, T, Matrix.toLin'_apply]
  obtain ⟨W, hW⟩ : ∃ W : Submodule ℝ (Fin n → ℝ), IsCompl V W := by
    first | exact V.exists_isCompl | exact exists_isCompl V | exact?
  have hinf : V ⊓ W = ⊥ := by first | exact hW.inf_eq_bot | exact hW.disjoint.eq_bot
  have hsup : V ⊔ W = ⊤ := by first | exact hW.sup_eq_top | exact hW.codisjoint.eq_top
  have hKs : K.IsSymm := by
    apply Matrix.ext
    intro i j
    exact congrFun (congrFun hK.isHermitian i) j
  have hpos (w : W) (hw : w ≠ 0) : 0 < glueQ K w := by
    have hg : 0 ≤ glueQ K w := glueQ_eq K w ▸ hK.dotProduct_mulVec_nonneg w
    apply lt_of_le_of_ne hg
    intro he
    have hk : K.mulVec (w : Fin n → ℝ) = 0 :=
      hK.dotProduct_mulVec_zero_iff.1 ((glueQ_eq K w).symm.trans he.symm)
    have hb : (w : Fin n → ℝ) ∈ (⊥ : Submodule ℝ (Fin n → ℝ)) := by
      rw [← hinf]
      exact ⟨(hV _).2 hk, w.property⟩
    exact hw (Subtype.ext (Submodule.mem_bot.mp hb))
  let S := Metric.sphere (0 : W) 1
  let R (w : W) := glueQ A w / glueQ K w
  have hne (w : W) (hw : w ∈ S) : w ≠ 0 := by
    rintro rfl
    have hh : dist (0 : W) 0 = 1 := hw
    simp at hh
  have hcM (M : Matrix (Fin n) (Fin n) ℝ) : Continuous (glueQ M) := by
    unfold glueQ
    fun_prop
  have hcR : ContinuousOn R S :=
    ((hcM A).comp continuous_subtype_val).continuousOn.div
      ((hcM K).comp continuous_subtype_val).continuousOn (fun w hw => (hpos w (hne w hw)).ne')
  have hcompact : IsCompact S := isCompact_sphere (0 : W) 1
  obtain ⟨c, hc⟩ := (hcompact.image_of_continuousOn hcR).bddAbove
  let C := max 1 c
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hscale (M : Matrix (Fin n) (Fin n) ℝ) (a : ℝ) (w : Fin n → ℝ) :
      glueQ M (a • w) = a ^ 2 * glueQ M w := by
    simp only [glueQ, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hbound (w : W) : glueQ A w ≤ C * glueQ K w := by
    by_cases hw : w = 0
    · simp [hw, glueQ]
    have hunit : ‖w‖⁻¹ • w ∈ S := by
      change dist (‖w‖⁻¹ • w) 0 = 1
      rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
    have he : R (‖w‖⁻¹ • w) = R w := by
      change glueQ A (‖w‖⁻¹ • (w : Fin n → ℝ)) / glueQ K (‖w‖⁻¹ • (w : Fin n → ℝ)) =
        glueQ A w / glueQ K w
      rw [hscale, hscale]
      field_simp [norm_ne_zero_iff.mpr hw, (hpos w hw).ne'] <;> ring
    have hr : R w ≤ c := hc ⟨_, hunit, he⟩
    exact (div_le_iff₀ (hpos w hw)).1 (hr.trans (le_max_right _ _))
  apply hbad C⁻¹ (inv_pos.mpr hC)
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  constructor
  · apply Matrix.ext
    intro i j
    change K j i + (-C⁻¹) * A j i = K i j + (-C⁻¹) * A i j
    rw [show K j i = K i j from congrFun (congrFun hKs i) j,
      show A j i = A i j from congrFun (congrFun hA i) j]
  · intro w
    have hmem : w ∈ V ⊔ W := by rw [hsup]; exact Submodule.mem_top
    obtain ⟨k, hk, v, hv, heq⟩ := Submodule.mem_sup.mp hmem
    have hKk := (hV k).1 hk
    have hAk := hall k hKk
    rw [← heq, ← glueQ_eq, glueQ_add, glueQ_smul, marked_q_add_null K hKs hKk,
      marked_q_add_null A hA hAk]
    have hb : glueQ A v ≤ C * glueQ K v := hbound ⟨v, hv⟩
    have hd : glueQ A v / C ≤ glueQ K v :=
      (div_le_iff₀ hC).2 (by simpa only [mul_comm (glueQ K v) C] using hb)
    rw [neg_mul, ← sub_eq_add_neg, mul_comm C⁻¹, ← div_eq_mul_inv]
    exact sub_nonneg.mpr hd

/-- The marked-kernel hypothesis on the Vámos graph patch follows from the
original cone representation; no strict feasibility or normalization is needed. -/
theorem vamos_pencil_marked_kernel {n : ℕ}
    (hH : IsHyperbolic vamosEight (fun _ => 1))
    (M : Option (Fin 7) → Matrix (Fin n) (Fin n) ℝ) (hM : ∀ i, (M i).IsSymm)
    (hrep : hyperbolicityCone vamosEight (fun _ => 1) =
      {x : Option (Fin 7) → ℝ | (∑ i, x i • M i).PosSemidef})
    (y : Fin 7 → ℝ) (hy : ∀ i, 1 ≤ y i ∧ y i ≤ 4 / 3) :
    ∃ v : Fin n → ℝ,
      (∑ i, vamosMarkedPoint y (-vamosIntercept y / vamosSlope y) i • M i).mulVec v = 0 ∧
        (M none).mulVec v ≠ 0 := by
  let t := -vamosIntercept y / vamosSlope y
  let B := ∑ i : Fin 7, y i • M (some i)
  have hsum (s : ℝ) : (∑ i, vamosMarkedPoint y s i • M i) = B + s • M none := by
    simp [Fintype.sum_option, B, vamosMarkedPoint, add_comm]
  have hcut (s : ℝ) : (B + s • M none).PosSemidef ↔ t ≤ s := by
    rw [← hsum]
    have hh := Set.ext_iff.mp hrep (vamosMarkedPoint y s)
    exact hh.symm.trans (vamos_marked_cone_section hH y hy s)
  change ∃ v, (∑ i, vamosMarkedPoint y t i • M i).mulVec v = 0 ∧ (M none).mulVec v ≠ 0
  rw [hsum]
  apply marked_kernel_of_threshold _ _ ((hcut t).2 le_rfl) (hM none)
  intro δ hδ hp
  have he : B + t • M none + (-δ) • M none = B + (t - δ) • M none := by
    rw [sub_smul, neg_smul]
    abel
  rw [he] at hp
  have ht := (hcut _).1 hp
  linarith

end
```
