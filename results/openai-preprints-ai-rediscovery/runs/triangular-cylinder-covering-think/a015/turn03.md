```lean
open scoped ENNReal

def railSlab_line (L : ℝ × ℝ) (t : ℝ) : ℝ := L.1 + L.2*t

def railSlab_strip (a b : ℝ) (L U : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {z | z.1 ∈ Icc a b ∧ z.2 ∈ Icc (railSlab_line L z.1) (railSlab_line U z.1)}

def railSlab_base (a b : ℝ) (Z : ℕ → ℝ × ℝ) (S : Finset ℕ) : Set (ℝ × ℝ) :=
  ⋃ i ∈ S, railSlab_strip a b (Z i) (Z (i+1))

noncomputable def railSlab_corner (Z : ℕ → ℝ × ℝ) (i : ℕ) (w : ℝ) : ℝ × ℝ :=
  if 0 ≤ w then Z (i+1) else Z i

private theorem railSlab_line_le {L U : ℝ × ℝ} {a b t : ℝ}
    (ha : railSlab_line L a ≤ railSlab_line U a)
    (hb : railSlab_line L b ≤ railSlab_line U b) (ht : t ∈ Icc a b) :
    railSlab_line L t ≤ railSlab_line U t := by
  dsimp only [railSlab_line] at ha hb ⊢
  rcases le_total L.2 U.2 with h | h
  · nlinarith only [ha, mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr ht.1)]
  · nlinarith only [hb, mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr ht.2)]

private theorem railSlab_measurable_strip (a b : ℝ) (L U : ℝ × ℝ) :
    MeasurableSet (railSlab_strip a b L U) := by
  change MeasurableSet ((Prod.fst ⁻¹' Icc a b) ∩
    ({z : ℝ × ℝ | railSlab_line L z.1 ≤ z.2} ∩
     {z : ℝ × ℝ | z.2 ≤ railSlab_line U z.1}))
  refine (measurable_fst measurableSet_Icc).inter
    ((measurableSet_le ?_ measurable_snd).inter (measurableSet_le measurable_snd ?_))
  all_goals unfold railSlab_line; fun_prop

theorem railSlab_strip_price {a b : ℝ} (hab : a ≤ b) (L U : ℝ × ℝ)
    (ha : railSlab_line L a ≤ railSlab_line U a)
    (hb : railSlab_line L b ≤ railSlab_line U b) :
    volume (railSlab_strip a b L U) =
      ENNReal.ofReal ((b-a) *
        (railSlab_line U ((a+b)/2) - railSlab_line L ((a+b)/2))) := by
  classical
  have hsec (t : ℝ) :
      volume (Prod.mk t ⁻¹' railSlab_strip a b L U) =
      (Icc a b).indicator (fun s => ENNReal.ofReal (railSlab_line U s - railSlab_line L s)) t := by
    by_cases ht : t ∈ Icc a b
    · have he : Prod.mk t ⁻¹' railSlab_strip a b L U =
          Icc (railSlab_line L t) (railSlab_line U t) := by
        ext x
        change (t ∈ Icc a b ∧ x ∈ Icc (railSlab_line L t) (railSlab_line U t)) ↔
          x ∈ Icc (railSlab_line L t) (railSlab_line U t)
        exact ⟨And.right, fun hx => ⟨ht, hx⟩⟩
      rw [he, Real.volume_Icc, indicator_of_mem ht]
    · have he : Prod.mk t ⁻¹' railSlab_strip a b L U = ∅ := by
        ext x
        change (t ∈ Icc a b ∧ x ∈ Icc (railSlab_line L t) (railSlab_line U t)) ↔ False
        exact ⟨fun hx => ht hx.1, False.elim⟩
      simp [he, ht]
  have hc : Continuous (fun s => railSlab_line U s - railSlab_line L s) := by
    unfold railSlab_line
    fun_prop
  have hn : ∀ᵐ t ∂(volume.restrict (Icc a b)),
      0 ≤ railSlab_line U t - railSlab_line L t := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with t ht
    exact sub_nonneg.mpr (railSlab_line_le ha hb ht)
  change (Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)) _ = _
  rw [Measure.prod_apply (railSlab_measurable_strip a b L U)]
  simp_rw [hsec]
  rw [lintegral_indicator measurableSet_Icc,
    ← ofReal_integral_eq_lintegral_ofReal hc.continuousOn.integrableOn_Icc hn]
  congr 1
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  have he : (fun t => railSlab_line U t - railSlab_line L t) =
      (fun t : ℝ => (U.1-L.1) + (U.2-L.2)*t^1) := by
    funext t
    simp only [railSlab_line, pow_one]
    ring
  rw [he]
  simp (disch := apply Continuous.intervalIntegrable <;> fun_prop) only
    [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
     intervalIntegral.integral_const, smul_eq_mul, integral_pow]
  unfold railSlab_line
  norm_num <;> ring

private theorem railSlab_bracket (Z : ℕ → ℝ) (n : ℕ) (hn : 0 < n)
    {x : ℝ} (hx : x ∈ Icc (Z 0) (Z n)) :
    ∃ i < n, x ∈ Icc (Z i) (Z (i+1)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : Z n ≤ x
    · exact ⟨n, Nat.lt_succ_self n, h, hx.2⟩
    · have hn' : n ≠ 0 := by
        rintro rfl
        exact h hx.1
      obtain ⟨i, hi, hxi⟩ := ih (Nat.pos_of_ne_zero hn') ⟨hx.1, (lt_of_not_ge h).le⟩
      exact ⟨i, Nat.lt_trans hi (Nat.lt_succ_self n), hxi⟩

private theorem railSlab_corner_bound (Z : ℕ → ℝ × ℝ) (i : ℕ) (w t x : ℝ)
    (hx : x ∈ Icc (railSlab_line (Z i) t) (railSlab_line (Z (i+1)) t)) :
    w*x ≤ w * railSlab_line (railSlab_corner Z i w) t := by
  by_cases hw : 0 ≤ w
  · simpa [railSlab_corner, hw] using mul_le_mul_of_nonneg_left hx.2 hw
  · simpa [railSlab_corner, hw] using mul_le_mul_of_nonpos_left hx.1 (lt_of_not_ge hw).le

/-- A one-fold slab cover, including cell boundaries. Each unbought cell is
assigned to a translating polygon by testing its extreme corner against each
face at both endpoints. The two rail bases are priced by midpoint widths. -/
theorem railSlab_polygon_certificate {κ ι : Type*} {n m : ℕ}
    (hn : 0 < n) (hm : 0 < m) {a b : ℝ} (hab : a ≤ b)
    (X Y : ℕ → ℝ × ℝ) (R S : Finset ℕ)
    (v : κ → ℝ × ℝ) (w : κ → ι → ℝ × ℝ) (d : κ → ι → ℝ)
    (hX : ∀ i ∈ R, ∀ t ∈ ({a,b} : Set ℝ),
      railSlab_line (X i) t ≤ railSlab_line (X (i+1)) t)
    (hY : ∀ j ∈ S, ∀ t ∈ ({a,b} : Set ℝ),
      railSlab_line (Y j) t ≤ railSlab_line (Y (j+1)) t)
    (hcell : ∀ i < n, ∀ j < m, i ∈ R ∨ j ∈ S ∨
      ∃ k : κ, ∀ h : ι, ∀ t ∈ ({a,b} : Set ℝ),
        (w k h).1 * (railSlab_line (railSlab_corner X i (w k h).1) t - (v k).1*t) +
        (w k h).2 * (railSlab_line (railSlab_corner Y j (w k h).2) t - (v k).2*t)
          ≤ d k h) :
    let B := railSlab_base a b X R
    let C := railSlab_base a b Y S
    let price := fun (Z : ℕ → ℝ × ℝ) (T : Finset ℕ) =>
      ∑ i ∈ T, ENNReal.ofReal ((b-a) *
        (railSlab_line (Z (i+1)) ((a+b)/2) - railSlab_line (Z i) ((a+b)/2)))
    MeasurableSet B ∧ MeasurableSet C ∧ volume B + volume C ≤ price X R + price Y S ∧
    ∀ t ∈ Icc a b,
      ∀ x ∈ Icc (railSlab_line (X 0) t) (railSlab_line (X n) t),
      ∀ y ∈ Icc (railSlab_line (Y 0) t) (railSlab_line (Y m) t),
        (t,x) ∈ B ∨ (t,y) ∈ C ∨ ∃ k : κ, ∀ h : ι,
          (w k h).1*(x-(v k).1*t) + (w k h).2*(y-(v k).2*t) ≤ d k h := by
  classical
  intro B C price
  have meas (Z : ℕ → ℝ × ℝ) (T : Finset ℕ) : MeasurableSet (railSlab_base a b Z T) :=
    MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ =>
      railSlab_measurable_strip a b (Z i) (Z (i+1))
  have cost (Z : ℕ → ℝ × ℝ) (T : Finset ℕ)
      (hZ : ∀ i ∈ T, ∀ t ∈ ({a,b} : Set ℝ),
        railSlab_line (Z i) t ≤ railSlab_line (Z (i+1)) t) :
      volume (railSlab_base a b Z T) ≤ price Z T := by
    have hu : volume (railSlab_base a b Z T) ≤
        ∑ i ∈ T, volume (railSlab_strip a b (Z i) (Z (i+1))) := by
      clear hZ
      induction T using Finset.induction_on with
      | empty => simp [railSlab_base]
      | insert i T hi ih =>
        have he : railSlab_base a b Z (insert i T) =
            railSlab_strip a b (Z i) (Z (i+1)) ∪ railSlab_base a b Z T := by
          ext z
          simp only [railSlab_base, Set.mem_iUnion, Set.mem_union, Finset.mem_insert]
          aesop
        rw [he, Finset.sum_insert hi]
        exact (measure_union_le _ _).trans (add_le_add le_rfl ih)
    apply hu.trans
    exact le_of_eq (Finset.sum_congr rfl fun i hi =>
      railSlab_strip_price hab _ _ (hZ i hi a (by simp)) (hZ i hi b (by simp)))
  refine ⟨meas X R, meas Y S, add_le_add (cost X R hX) (cost Y S hY), ?_⟩
  intro t ht x hx y hy
  obtain ⟨i, hi, hxi⟩ := railSlab_bracket (fun i => railSlab_line (X i) t) n hn hx
  obtain ⟨j, hj, hyj⟩ := railSlab_bracket (fun j => railSlab_line (Y j) t) m hm hy
  rcases hcell i hi j hj with hR | hS | ⟨k, hk⟩
  · exact Or.inl (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hR, ht, hxi⟩⟩)
  · exact Or.inr (Or.inl (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hS, ht, hyj⟩⟩))
  · refine Or.inr (Or.inr ⟨k, ?_⟩)
    intro h
    let L := railSlab_corner X i (w k h).1
    let U := railSlab_corner Y j (w k h).2
    let F : ℝ × ℝ := ((w k h).1*L.1 + (w k h).2*U.1,
      (w k h).1*(L.2-(v k).1) + (w k h).2*(U.2-(v k).2))
    have he (s : ℝ) : railSlab_line F s =
        (w k h).1*(railSlab_line L s - (v k).1*s) +
        (w k h).2*(railSlab_line U s - (v k).2*s) := by
      dsimp [F, railSlab_line]
      ring
    have hh (s : ℝ) (hs : s ∈ ({a,b} : Set ℝ)) :
        railSlab_line F s ≤ railSlab_line (d k h,0) s := by
      rw [he s, show railSlab_line (d k h,0) s = d k h by simp [railSlab_line]]
      exact hk h s hs
    have H := railSlab_line_le (hh a (by simp)) (hh b (by simp)) ht
    rw [he] at H
    change (w k h).1*(railSlab_line L t - (v k).1*t) +
      (w k h).2*(railSlab_line U t - (v k).2*t) ≤ d k h + 0*t at H
    have Hx : (w k h).1*x ≤ (w k h).1*railSlab_line L t :=
      railSlab_corner_bound X i _ t x hxi
    have Hy : (w k h).2*y ≤ (w k h).2*railSlab_line U t :=
      railSlab_corner_bound Y j _ t y hyj
    linarith only [H, Hx, Hy]
```
