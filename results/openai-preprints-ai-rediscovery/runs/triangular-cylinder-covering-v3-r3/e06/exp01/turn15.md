```lean
open Set MeasureTheory

private def stripeAff (k t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (k*p.1+t,p.2)
private def stripeCT (p : ℝ × ℝ) : ℝ × ℝ := (2*(p.1+p.2)-1,p.1-p.2)
private def stripeSign (e : Bool) (c : ℝ) := if e then -c else c
private def stripeRef (e : Bool) (p : ℝ × ℝ) : ℝ × ℝ := (p.1,stripeSign e p.2)
private def stripeHalf (e : Bool) (S : Set (ℝ × ℝ)) :=
  if e then S ∩ {p | p.2 ≤ 0} else S ∩ {p | 0 ≤ p.2}

private lemma stripeRef_pres (e : Bool) : MeasurePreserving (stripeRef e) volume volume := by
  cases e
  · exact MeasurePreserving.id _
  · exact (MeasurePreserving.id (volume : Measure ℝ)).prod
      (Measure.measurePreserving_neg (volume : Measure ℝ))

private lemma stripeHalf_meas (e : Bool) {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) :
    MeasurableSet (stripeHalf e S) := by
  cases e
  · exact hS.inter (measurableSet_le measurable_const measurable_snd)
  · exact hS.inter (measurableSet_le measurable_snd measurable_const)

private def stripePull (e : Bool) (k t : ℝ) (S : Set (ℝ × ℝ)) :=
  stripeAff k t ⁻¹' (stripeRef e ⁻¹' stripeHalf e S)

private lemma stripePull_meas (e : Bool) (k t : ℝ) {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) :
    MeasurableSet (stripePull e k t S) :=
  (show Continuous (stripeAff k t) by unfold stripeAff; fun_prop).measurable
    ((stripeRef_pres e).measurable (stripeHalf_meas e hS))

private lemma stripePull_mem (e : Bool) {k t z c : ℝ} (hc : 0 ≤ c)
    {S : Set (ℝ × ℝ)} (h : (k*z+t,stripeSign e c) ∈ S) :
    (z,c) ∈ stripePull e k t S := by
  cases e
  · exact ⟨h,hc⟩
  · exact ⟨h,neg_nonpos.mpr hc⟩

private lemma stripeCombine (C : ENNReal) (X U V : Bool → ENNReal) (x u v : ENNReal)
    (hx : X false + X true ≤ x) (hu : U false + U true ≤ u) (hv : V false + V true ≤ v)
    (H : ∀ e, ENNReal.ofReal (1/4) ≤ ENNReal.ofReal (1/4)*C +
      (ENNReal.ofReal (1/2)*X e + (ENNReal.ofReal (1/2)*U e + ENNReal.ofReal (1/2)*V e))) :
    1 ≤ C + (x + (u+v)) := by
  let q := ENNReal.ofReal (1/4)
  let h := ENNReal.ofReal (1/2)
  let d := ENNReal.ofReal 2
  have E : d*(q+q) = 1 := by
    dsimp only [d,q]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have F : d*h = 1 := by
    dsimp only [d,h]
    rw [← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  let L := fun e => q*C + (h*X e + (h*U e + h*V e))
  calc
    1 = d*(q+q) := E.symm
    _ ≤ d*(L false + L true) := mul_le_mul_right (add_le_add (H false) (H true)) _
    _ = (d*(q+q))*C + ((d*h)*(X false+X true) +
        ((d*h)*(U false+U true) + (d*h)*(V false+V true))) := by dsimp only [L]; ring
    _ ≤ _ := by simp only [E,F,one_mul]; exact add_le_add le_rfl (add_le_add hx (add_le_add hu hv))

private lemma signed_four_stripes_of_folded
    (folded : ∀ (C X U V : Set (ℝ × ℝ)), MeasurableSet C → MeasurableSet X →
      MeasurableSet U → MeasurableSet V →
      (∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → a+b+c ≤ 1 →
        (a,b) ∈ C ∨ (a+b,c) ∈ X ∨ (a,c) ∈ U ∨ (b,c) ∈ V) →
      ENNReal.ofReal (1/4) ≤ volume C + (volume X + (volume U + volume V)))
    (aff : ∀ k t : ℝ, k ≠ 0 → ∀ S : Set (ℝ × ℝ), MeasurableSet S →
      volume (stripeAff k t ⁻¹' S) = ENNReal.ofReal |k⁻¹| * volume S)
    (ct : ∀ C : Set (ℝ × ℝ), MeasurableSet C →
      volume (stripeCT ⁻¹' C) = ENNReal.ofReal (1/4) * volume C)
    (sides : ∀ S : Set (ℝ × ℝ), MeasurableSet S →
      volume (stripeHalf false S) + volume (stripeHalf true S) ≤ volume S)
    (C X U V : Set (ℝ × ℝ)) (hC : MeasurableSet C) (hX : MeasurableSet X)
    (hU : MeasurableSet U) (hV : MeasurableSet V)
    (hcover : ∀ x s w : ℝ, 2*|s| ≤ 1+x → 2*|w| ≤ 1-x →
      (x,s) ∈ C ∨ (x,w) ∈ X ∨ (s+x/2,w) ∈ U ∨ (s-x/2,w) ∈ V) :
    1 ≤ volume C + (volume X + (volume U + volume V)) := by
  have W (e : Bool) (k t : ℝ) (hk : k = 2 ∨ k = -2) (S : Set (ℝ × ℝ))
      (hS : MeasurableSet S) :
      volume (stripePull e k t S) = ENNReal.ofReal (1/2) * volume (stripeHalf e S) := by
    have hm := stripeHalf_meas e hS
    unfold stripePull
    rw [aff _ _ (by rcases hk with rfl|rfl <;> norm_num) _ ((stripeRef_pres e).measurable hm),
      (stripeRef_pres e).measure_preimage hm.nullMeasurableSet]
    rcases hk with rfl|rfl <;> norm_num
  apply stripeCombine (volume C) (fun e => volume (stripeHalf e X))
    (fun e => volume (stripeHalf e U)) (fun e => volume (stripeHalf e V)) _ _ _
    (sides _ hX) (sides _ hU) (sides _ hV)
  intro e
  have hc : MeasurableSet (stripeCT ⁻¹' C) :=
    (show Continuous stripeCT by unfold stripeCT; fun_prop).measurable hC
  have H := folded (stripeCT ⁻¹' C) (stripePull e 2 (-1) X) (stripePull e 2 (-1/2) U)
    (stripePull e (-2) (1/2) V) hc (stripePull_meas _ _ _ hX) (stripePull_meas _ _ _ hU)
    (stripePull_meas _ _ _ hV) (by
      intro a b c ha hb hc habc
      have hs : 2*|a-b| ≤ 1+(2*(a+b)-1) := by
        rcases le_total a b with h|h
        · rw [abs_of_nonpos (sub_nonpos.mpr h)]
          linarith
        · rw [abs_of_nonneg (sub_nonneg.mpr h)]
          linarith
      have hw : |stripeSign e c| = c := by cases e <;> simp [stripeSign,abs_of_nonneg hc]
      rcases hcover (2*(a+b)-1) (a-b) (stripeSign e c) hs (by rw [hw]; linarith)
        with h|h|h|h
      · exact Or.inl h
      · exact Or.inr (Or.inl (stripePull_mem e hc (by simpa only [sub_eq_add_neg] using h)))
      · rw [show a-b+(2*(a+b)-1)/2 = 2*a+(-1/2) by ring] at h
        exact Or.inr (Or.inr (Or.inl (stripePull_mem e hc h)))
      · rw [show a-b-(2*(a+b)-1)/2 = -2*b+1/2 by ring] at h
        exact Or.inr (Or.inr (Or.inr (stripePull_mem e hc h))))
  rw [ct _ hC,W _ _ _ (Or.inl rfl) _ hX,W _ _ _ (Or.inl rfl) _ hU,
    W _ _ _ (Or.inr rfl) _ hV] at H
  exact H
```
