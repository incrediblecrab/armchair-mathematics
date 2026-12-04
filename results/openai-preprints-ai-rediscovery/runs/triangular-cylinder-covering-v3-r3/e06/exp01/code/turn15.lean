import Mathlib

open Set MeasureTheory

namespace Problem

abbrev Space := EuclideanSpace ℝ (Fin 3)

def IsConvexBody (K : Set Space) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty

noncomputable def projection (u z : Space) : Space := z - (inner ℝ u z) • u

noncomputable def area (B : Set Space) : ℝ := (Measure.euclideanHausdorffMeasure 2 B).toReal

noncomputable def shadowArea (K : Set Space) (u : Space) : ℝ := area (projection u '' K)

noncomputable def minShadowArea (K : Set Space) : ℝ :=
  sInf {a : ℝ | ∃ u : Space, ‖u‖ = 1 ∧ a = shadowArea K u}

structure Cylinder where
  axis : Space
  base : Set Space
  unit_axis : ‖axis‖ = 1
  perpendicular : ∀ z ∈ base, inner ℝ axis z = 0
  measurable : MeasurableSet base
  finite_area : Measure.euclideanHausdorffMeasure 2 base ≠ ⊤

def Cylinder.carrier (c : Cylinder) : Set Space :=
  {z | ∃ b ∈ c.base, ∃ r : ℝ, z = b + r • c.axis}

def Covers (K : Set Space) {m : ℕ} (c : Fin m → Cylinder) : Prop :=
  ∀ z ∈ K, ∃ i : Fin m, z ∈ (c i).carrier

noncomputable def totalArea {m : ℕ} (c : Fin m → Cylinder) : ℝ :=
  ∑ i : Fin m, area (c i).base

def P : Prop :=
  ∀ K : Set Space, IsConvexBody K → ∀ (m : ℕ) (c : Fin m → Cylinder),
    Covers K c → minShadowArea K / 2 ≤ totalArea c


-- from e01/library/l00
open Set Filter MeasureTheory Real intervalIntegral in
lemma crossing_section_profile_integral (miss : ℝ → ENNReal)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) (1/2))
    (hprofile : ∀ s ∈ Icc (1/2-r) (1/2+r),
      ENNReal.ofReal (r^2 - (s-1/2)^2) ≤ miss s) :
    ENNReal.ofReal (4/3 * r^3) ≤ ∫⁻ s in Ioc (1/2-r) (1/2+r), miss s := by
  let a : ℝ := 1/2-r
  let b : ℝ := 1/2+r
  have hab : a ≤ b := by dsimp only [a,b]; linarith [hr.1]
  have hi : IntervalIntegrable (fun s : ℝ => r^2 - (s-1/2)^2) volume a b :=
    (show Continuous (fun s : ℝ => r^2 - (s-1/2)^2) by fun_prop).intervalIntegrable a b
  have hval : (∫ s in a..b, r^2 - (s-1/2)^2) = 4/3*r^3 := by
    have hi₀ : IntervalIntegrable (fun _ : ℝ => r^2-1/4) volume a b :=
      continuous_const.intervalIntegrable a b
    have hi₁ : IntervalIntegrable (fun s : ℝ => s) volume a b :=
      continuous_id.intervalIntegrable a b
    have hi₂ : IntervalIntegrable (fun s : ℝ => s^2) volume a b :=
      (show Continuous (fun s : ℝ => s^2) by fun_prop).intervalIntegrable a b
    have hi₃ : IntervalIntegrable (fun s : ℝ => s-s^2) volume a b := hi₁.sub hi₂
    calc
      _ = ∫ s in a..b, (r^2-1/4) + (s-s^2) := by
        apply intervalIntegral.integral_congr
        intro s _
        ring
      _ = 4/3*r^3 := by
        rw [intervalIntegral.integral_add hi₀ hi₃, intervalIntegral.integral_sub hi₁ hi₂,
          intervalIntegral.integral_const, integral_id, integral_pow]
        simp only [smul_eq_mul, a, b]
        ring
  have hmem : ∀ᵐ s ∂(volume.restrict (Ioc a b)), s ∈ Ioc a b :=
    ae_restrict_mem measurableSet_Ioc
  have hpos : ∀ᵐ s ∂(volume.restrict (Ioc a b)), 0 ≤ r^2 - (s-1/2)^2 := by
    filter_upwards [hmem] with s hs
    change 1/2-r < s ∧ s ≤ 1/2+r at hs
    nlinarith only [mul_nonneg (sub_nonneg.mpr hs.1.le) (sub_nonneg.mpr hs.2)]
  have hion : IntegrableOn (fun s : ℝ => r^2 - (s-1/2)^2) (Ioc a b) volume := by
    first | exact hi.1 | exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hi
  change ENNReal.ofReal (4/3 * r^3) ≤ ∫⁻ s in Ioc a b, miss s
  rw [← hval, intervalIntegral.integral_of_le hab, ofReal_integral_eq_lintegral_ofReal hion hpos]
  apply lintegral_mono_ae
  filter_upwards [hmem] with s hs
  exact hprofile s ⟨hs.1.le, hs.2⟩

-- from e03/library/l00
open Set
open scoped BigOperators

private lemma fan_hybrid {a b : Fin 4 → ℝ} (ha : ∀ i, a i ≤ 1/2)
    (hb : ∀ i, b i ≤ 1/2) (hs : ∑ i, a i = 1) (I : Finset (Fin 4))
    {i j : Fin 4} (hij : i ≠ j) :
    ∑ k ∈ I, (b k-a k) ≤
      (if i ∈ I then b i else a i) + (if j ∈ I then b j else a j) := by
  classical
  let m := fun k : Fin 4 => if k ∈ I then b k else a k
  have hm (k : Fin 4) : m k ≤ 1/2 := by
    dsimp [m]
    split <;> first | exact ha k | exact hb k
  have he : ∑ k, m k = 1 + ∑ k ∈ I, (b k-a k) := by
    calc
      _ = ∑ k : Fin 4, (a k + if k ∈ I then b k-a k else 0) := by
        apply Finset.sum_congr rfl
        intro k _
        by_cases h : k ∈ I <;> simp [m,h]
      _ = _ := by
        rw [Finset.sum_add_distrib, hs, ← Finset.sum_filter]
        simp
  have H := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 4)))
    (f := m) (g := fun k =>
      (if k=i then m i-1/2 else 0) + (if k=j then m j-1/2 else 0) + 1/2) (by
      intro k _
      by_cases hki : k=i
      · subst k
        simp [hij]
      · by_cases hkj : k=j
        · subst k
          simp [Ne.symm hij]
        · simpa [hki,hkj] using hm k)
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at H
  change _ ≤ m i + m j
  linarith only [he,H]

private lemma fan_travel {a b p : Fin 4 → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (I : Finset (Fin 4)) :
    let r := ∑ k ∈ I, p k
    ∃ i, 0 < p i ∧ ∃ e ≥ 0, (if i ∈ I then b i else a i) ≤ e ∧
      ∀ k, p k*e ≤ (1-r)*a k + r*b k := by
  classical
  let r := ∑ k ∈ I, p k
  let v := fun k : Fin 4 => (1-r)*a k + r*b k
  change ∃ i, 0 < p i ∧ ∃ e ≥ 0, _ ≤ e ∧ ∀ k, p k*e ≤ v k
  have sub (J : Finset (Fin 4)) : ∑ k ∈ J, p k ≤ 1 := by
    rw [← hs]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J) (by
      intro k _ _
      exact hp k)
  have hr₀ : 0 ≤ r := Finset.sum_nonneg (by intro k _; exact hp k)
  have hr₁ : r ≤ 1 := sub I
  have hv (k : Fin 4) : 0 ≤ v k :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr hr₁) (ha k)) (mul_nonneg hr₀ (hb k))
  let T := Finset.univ.filter (fun k : Fin 4 => 0 < p k)
  have hT : T.Nonempty := by
    by_contra hn
    have hz (k : Fin 4) : p k = 0 := by
      by_contra hnz
      exact hn ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_of_le_of_ne (hp k) (Ne.symm hnz)⟩⟩
    simp [hz] at hs
  obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image T (fun k => v k / p k) hT
  have hpi : 0 < p i := (Finset.mem_filter.mp hi).2
  refine ⟨i,hpi,v i/p i,div_nonneg (hv i) hpi.le,?_,?_⟩
  · apply (le_div_iff₀ hpi).mpr
    change _ ≤ (1-r)*a i + r*b i
    by_cases h : i ∈ I
    · simp only [h,ite_true]
      have hpr : p i ≤ r := Finset.single_le_sum (fun k _ => hp k) h
      nlinarith only [mul_nonneg (sub_nonneg.mpr hpr) (hb i),
        mul_nonneg (sub_nonneg.mpr hr₁) (ha i)]
    · simp only [h,ite_false]
      have hpr := sub (insert i I)
      rw [Finset.sum_insert h] at hpr
      change p i+r ≤ 1 at hpr
      nlinarith only [mul_nonneg (show 0 ≤ 1-r-p i by linarith) (ha i),
        mul_nonneg hr₀ (hb i)]
  · intro k
    by_cases hk : 0 < p k
    · have hkt : k ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩
      simpa only [mul_comm (p k)] using (le_div_iff₀ hk).mp (hmin k hkt)
    · rw [le_antisymm (le_of_not_gt hk) (hp k), zero_mul]
      exact hv k

lemma fan_medial_fiber {a b p q : Fin 4 → ℝ}
    (ha : ∀ i, a i ∈ Icc (0 : ℝ) (1/2)) (hb : ∀ i, b i ∈ Icc (0 : ℝ) (1/2))
    (hsa : ∑ i, a i = 1) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hsp : ∑ i, p i = 1) (hsq : ∑ i, q i = 1) (hd : ∀ i, p i*q i = 0)
    (c : ℝ) :
    ∃ r ∈ Icc (0 : ℝ) 1, ∃ s ∈ Icc (0 : ℝ) 1, ∃ e ≥ 0, ∃ f ≥ 0,
      (∀ k, 0 ≤ (1-r)*a k+r*b k-e*(p k-q k)) ∧
      (∀ k, 0 ≤ (1-s)*a k+s*b k+f*(p k-q k)) ∧
      ∑ k, max (b k-a k+c*(p k-q k)) 0 ≤ e+f+(r-s)*c := by
  classical
  let w := fun k => b k-a k+c*(p k-q k)
  let I := Finset.univ.filter (fun k => 0 < w k)
  let r := ∑ k ∈ I, p k
  let s := ∑ k ∈ I, q k
  have unitSum {g : Fin 4 → ℝ} (hg : ∀ i, 0 ≤ g i) (hsg : ∑ i, g i = 1) :
      ∑ k ∈ I, g k ∈ Icc (0 : ℝ) 1 := by
    refine ⟨Finset.sum_nonneg (by intro k _; exact hg k),?_⟩
    rw [← hsg]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I) (by
      intro k _ _
      exact hg k)
  obtain ⟨i,hi,e,he,hei,hep⟩ := fan_travel (fun k => (ha k).1) (fun k => (hb k).1) hp hsp I
  obtain ⟨j,hj,f,hf,hfj,hfq⟩ := fan_travel (fun k => (ha k).1) (fun k => (hb k).1) hq hsq I
  have hij : i ≠ j := by
    rintro rfl
    exact (mul_pos hi hj).ne' (hd i)
  have H := fan_hybrid (fun k => (ha k).2) (fun k => (hb k).2) hsa I hij
  refine ⟨r,unitSum hp hsp,s,unitSum hq hsq,e,he,f,hf,?_,?_,?_⟩
  · intro k
    have h : p k*e ≤ (1-r)*a k+r*b k := hep k
    nlinarith only [h,mul_nonneg he (hq k)]
  · intro k
    have h : q k*f ≤ (1-s)*a k+s*b k := hfq k
    nlinarith only [h,mul_nonneg hf (hp k)]
  · have hmax : ∑ k, max (w k) 0 = ∑ k ∈ I, w k := by
      dsimp [I]
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro k _
      by_cases h : 0 < w k
      · simp only [h, ite_true, max_eq_left h.le]
      · simp only [h, ite_false, max_eq_right (le_of_not_gt h)]
    change ∑ k, max (w k) 0 ≤ _
    rw [hmax]
    dsimp only [w]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib (f := p) (g := q)]
    change _ + c*(r-s) ≤ _
    linarith only [H,hei,hfj]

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



end Problem
