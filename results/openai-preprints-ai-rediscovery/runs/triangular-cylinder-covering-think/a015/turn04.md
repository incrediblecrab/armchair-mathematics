```lean
private theorem faceChoice_positivePart_step (x y : ℝ) :
    (max (x+y) 0)^2 ≤ (max x 0)^2 + 2 * max x 0 * y + y^2 := by
  rcases le_total 0 x with hx | hx
  · rw [max_eq_left hx]
    rcases le_total 0 (x+y) with h | h
    · rw [max_eq_left h]
      nlinarith only []
    · rw [max_eq_right h]
      nlinarith only [sq_nonneg (x+y)]
  · rw [max_eq_right hx]
    rcases le_total 0 (x+y) with h | h
    · rw [max_eq_left h]
      have H := pow_le_pow_left₀ h (show x+y ≤ y by linarith only [hx]) 2
      linarith only [H]
    · rw [max_eq_right h]
      nlinarith only [sq_nonneg y]

private theorem faceChoice_matrix_alternative {k n : ℕ} (hk : 0 < k)
    (M : Fin k → Fin n → ℝ) :
    (∃ w : Fin k → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      ∀ j, (∑ i, w i * M i j) ≤ 0) ∨
    (∃ x : Fin n → ℝ, (∀ j, 0 ≤ x j) ∧ (∑ j, x j) = 1 ∧
      ∀ i, 0 < ∑ j, x j * M i j) := by
  classical
  let S : Set (Fin k → ℝ) :=
    Icc 0 1 ∩ (fun w : Fin k → ℝ => ∑ i, w i) ⁻¹' {1}
  have hclosed : IsClosed ((fun w : Fin k → ℝ => ∑ i, w i) ⁻¹' ({1} : Set ℝ)) :=
    isClosed_singleton.preimage (by fun_prop)
  have hcompact : IsCompact S := by
    first
    | exact isCompact_Icc.inter_right hclosed
    | exact isCompact_Icc.of_isClosed_subset (isClosed_Icc.inter hclosed) inter_subset_left
  have memS (w : Fin k → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : (∑ i, w i) = 1) :
      w ∈ S := by
    refine ⟨⟨hw, ?_⟩, hs⟩
    intro i
    change w i ≤ 1
    rw [← hs]
    exact Finset.single_le_sum (fun j _ => hw j) (Finset.mem_univ i)
  let e (i l : Fin k) : ℝ := if l = i then 1 else 0
  have he0 (i l : Fin k) : 0 ≤ e i l := by
    dsimp [e]
    split <;> norm_num
  have he1 (i : Fin k) : (∑ l, e i l) = 1 := by simp [e]
  let i₀ : Fin k := ⟨0,hk⟩
  have hne : S.Nonempty := ⟨e i₀, memS _ (he0 i₀) (he1 i₀)⟩
  let col (w : Fin k → ℝ) (j : Fin n) : ℝ := ∑ i, w i * M i j
  let loss (w : Fin k → ℝ) : ℝ := ∑ j, (max (col w j) 0)^2
  have hc : Continuous loss := by
    dsimp [loss, col]
    fun_prop
  obtain ⟨u, huS, hmin⟩ := hcompact.exists_isMinOn hne hc.continuousOn
  have hu : ∀ i, 0 ≤ u i := huS.1.1
  have hu1 : (∑ i, u i) = 1 := huS.2
  by_cases hdone : ∀ j, col u j ≤ 0
  · exact Or.inl ⟨u, hu, hu1, hdone⟩
  right
  push_neg at hdone
  obtain ⟨j₀, hj₀⟩ := hdone
  let p (j : Fin n) := max (col u j) 0
  have hp (j : Fin n) : 0 ≤ p j := le_max_right _ _
  have hp₀ : 0 < p j₀ := hj₀.trans_le (le_max_left _ _)
  have hN : 0 < ∑ j, p j := hp₀.trans_le
    (Finset.single_le_sum (fun j _ => hp j) (Finset.mem_univ j₀))
  have hloss : 0 < loss u := by
    change 0 < ∑ j, (p j)^2
    exact (pow_pos hp₀ 2).trans_le
      (Finset.single_le_sum (fun j _ => sq_nonneg (p j)) (Finset.mem_univ j₀))
  have dir (i : Fin k) : 0 ≤ ∑ j, p j * (M i j - col u j) := by
    let d (j : Fin n) := M i j - col u j
    let H := ∑ j, p j * d j
    let D := ∑ j, (d j)^2
    have hD : 0 ≤ D := Finset.sum_nonneg fun j _ => sq_nonneg (d j)
    have hD1 : 0 < D+1 := by linarith only [hD]
    change 0 ≤ H
    by_contra! hH
    let t := min 1 ((-H)/(D+1))
    have ht : 0 < t := lt_min (by norm_num) (div_pos (neg_pos.mpr hH) hD1)
    have ht1 : t ≤ 1 := min_le_left _ _
    have htD : t*(D+1) ≤ -H := (le_div_iff₀ hD1).mp (min_le_right _ _)
    let v (l : Fin k) := (1-t)*u l + t*e i l
    have hv : v ∈ S := by
      apply memS
      · intro l
        exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) (hu l))
          (mul_nonneg ht.le (he0 i l))
      · simp only [v, Finset.sum_add_distrib, ← Finset.mul_sum, hu1, he1]
        ring
    have hminv : loss u ≤ loss v := by
      first | exact hmin hv | exact hmin v hv
    have hmix (j : Fin n) : col v j = col u j + t*d j := by
      have heM : (∑ l, e i l * M l j) = M i j := by simp [e, ite_mul]
      calc
        col v j = ∑ l, ((1-t)*(u l*M l j) + t*(e i l*M l j)) := by
          apply Finset.sum_congr rfl
          intro l _
          dsimp only [v]
          ring
        _ = col u j + t*d j := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, heM]
          dsimp only [d, col]
          ring
    have hterm (j : Fin n) :
        (max (col v j) 0)^2 ≤ (p j)^2 + (2*t)*(p j*d j) + t^2*(d j)^2 := by
      rw [hmix]
      calc
        _ ≤ (p j)^2 + 2*p j*(t*d j) + (t*d j)^2 := faceChoice_positivePart_step _ _
        _ = _ := by ring
    have htotal := Finset.sum_le_sum (s := Finset.univ) fun j _ => hterm j
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at htotal
    change loss v ≤ loss u + (2*t)*H + t^2*D at htotal
    nlinarith only [hminv, htotal, mul_le_mul_of_nonneg_left htD ht.le,
      mul_neg_of_pos_of_neg ht hH, sq_nonneg t]
  have hpay (i : Fin k) : 0 < ∑ j, p j * M i j := by
    have hpq (j : Fin n) : p j * col u j = (p j)^2 := by
      rcases le_total 0 (col u j) with h | h
      · simp [p, max_eq_left h, pow_two]
      · simp [p, max_eq_right h]
    have h := dir i
    simp only [mul_sub, Finset.sum_sub_distrib, hpq] at h
    change 0 ≤ (∑ j, p j * M i j) - loss u at h
    linarith only [hloss, h]
  refine ⟨fun j => (∑ l, p l)⁻¹ * p j,
    fun j => mul_nonneg (inv_nonneg.mpr hN.le) (hp j), ?_, ?_⟩
  · rw [← Finset.mul_sum, inv_mul_cancel₀ hN.ne']
  · intro i
    simp only [mul_assoc, ← Finset.mul_sum]
    exact mul_pos (inv_pos.mpr hN) (hpay i)

/-- Exact coverage test for a candidate counterexample with polygonal bases.
A base may be a union of overlapping pieces with the same owner; it is still
one cylinder. For each choice of a potentially violated face of every piece,
one probability vector certifies coverage by inequalities at the body vertices.
No subdivision, positive clearance, or whole-cell assignment is required. -/
theorem faceChoice_polygon_union_cover_iff {n m k r : ℕ} (hk : 0 < k)
    (v : Fin n → Space) (c : Fin m → Cylinder) (owner : Fin k → Fin m)
    (F : Fin k → Fin r → Space →ₗ[ℝ] ℝ) (b : Fin k → Fin r → ℝ)
    (hker : ∀ p h, F p h (c (owner p)).axis = 0)
    (hbase : ∀ i z, inner ℝ (c i).axis z = 0 →
      (z ∈ (c i).base ↔ ∃ p : Fin k, owner p = i ∧ ∀ h, F p h z ≤ b p h)) :
    Covers (convexHull ℝ (range v)) c ↔
      ∀ s : Fin k → Fin r, ∃ w : Fin k → ℝ,
        (∀ p, 0 ≤ w p) ∧ (∑ p, w p) = 1 ∧
        ∀ j, (∑ p, w p * (F p (s p) (v j) - b p (s p))) ≤ 0 := by
  classical
  have hperp (i : Fin m) (z : Space) :
      inner ℝ (c i).axis (projection (c i).axis z) = 0 := by
    simp [projection, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, (c i).unit_axis]
  have hinv (i : Fin m) (p : Fin k) (hi : owner p = i) (z : Space) (h : Fin r) :
      F p h (projection (c i).axis z) = F p h z := by
    rw [← hi]
    simp [projection, hker]
  have car (z : Space) : (∃ i, z ∈ (c i).carrier) ↔
      ∃ p, ∀ h, F p h z ≤ b p h := by
    constructor
    · rintro ⟨i, hi⟩
      rw [quarterGrid_carrier_eq_preimage] at hi
      obtain ⟨p, hpi, hp⟩ := (hbase i _ (hperp i z)).1 hi
      exact ⟨p, fun h => by simpa only [hinv i p hpi z h] using hp h⟩
    · rintro ⟨p, hp⟩
      refine ⟨owner p, ?_⟩
      rw [quarterGrid_carrier_eq_preimage]
      apply (hbase (owner p) _ (hperp _ z)).2
      exact ⟨p, rfl, fun h => by rw [hinv (owner p) p rfl z h]; exact hp h⟩
  constructor
  · intro hc s
    rcases faceChoice_matrix_alternative hk
      (fun p j => F p (s p) (v j) - b p (s p)) with hw | ⟨x, hx, hx1, hstrict⟩
    · exact hw
    · exfalso
      let z := ∑ j, x j • v j
      have hmem (j : Fin n) : v j ∈ convexHull ℝ (range v) :=
        subset_convexHull ℝ _ ⟨j, rfl⟩
      have hz : z ∈ convexHull ℝ (range v) := by
        first
        | exact (convex_convexHull ℝ (range v)).sum_mem
            (fun j _ => hx j) hx1 (fun j _ => hmem j)
        | exact (convex_convexHull ℝ (range v)).sum_mem Finset.univ
            (fun j _ => hx j) hx1 (fun j _ => hmem j)
      obtain ⟨p, hp⟩ := (car z).1 (hc z hz)
      have he : (∑ j, x j * (F p (s p) (v j) - b p (s p))) =
          F p (s p) z - b p (s p) := by
        simp only [z, map_sum, map_smul, smul_eq_mul, mul_sub,
          Finset.sum_sub_distrib, ← Finset.sum_mul, hx1, one_mul]
      have h := hstrict p
      rw [he] at h
      exact (not_lt_of_ge (hp (s p))) (sub_pos.mp h)
  · intro cert z hz
    apply (car z).2
    by_contra hnot
    have fail (p : Fin k) : ∃ h, b p h < F p h z := by
      by_contra! hn
      exact hnot ⟨p, hn⟩
    choose s hs using fail
    obtain ⟨w, hw, hw1, hcert⟩ := cert s
    let G : Space →ₗ[ℝ] ℝ := ∑ p, w p • F p (s p)
    let B := ∑ p, w p * b p (s p)
    have he (y : Space) : G y - B = ∑ p, w p * (F p (s p) y - b p (s p)) := by
      simp [G, B, LinearMap.sum_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
    have hverts : range v ⊆ {y | G y ≤ B} := by
      rintro _ ⟨j, rfl⟩
      apply sub_nonpos.mp
      rw [he]
      exact hcert j
    have hcv : Convex ℝ {y | G y ≤ B} := by
      intro x hx y hy a d ha hd had
      change G x ≤ B at hx
      change G y ≤ B at hy
      change G (a • x + d • y) ≤ B
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      calc
        _ ≤ a*B + d*B := add_le_add (mul_le_mul_of_nonneg_left hx ha)
          (mul_le_mul_of_nonneg_left hy hd)
        _ = B := by rw [← add_mul, had, one_mul]
    have hle : G z ≤ B := convexHull_min hverts hcv hz
    have hpositive : ∃ p, 0 < w p := by
      by_contra! hn
      have H := Finset.sum_nonpos (s := Finset.univ) fun p _ => hn p
      linarith only [hw1, H]
    obtain ⟨p, hp⟩ := hpositive
    have hh : 0 < ∑ q, w q * (F q (s q) z - b q (s q)) :=
      (mul_pos hp (sub_pos.mpr (hs p))).trans_le
        (Finset.single_le_sum (fun q _ => mul_nonneg (hw q) (sub_nonneg.mpr (hs q).le))
          (Finset.mem_univ p))
    rw [← he] at hh
    exact (not_lt_of_ge hle) (sub_pos.mp hh)
```
