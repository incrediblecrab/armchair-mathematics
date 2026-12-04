```lean
namespace SpoiledCells

open Set Filter Topology MeasureTheory
open scoped ENNReal

theorem oriented_taylor_energy {F D A G : ℝ → ℝ}
    (hF : ∀ t, HasDerivAt F (D t) t) (hD : ∀ t, HasDerivAt D (A t) t)
    (hA : ∀ t, HasDerivAt A (G t) t) (hG : Continuous G)
    {u : ℝ} (hu : F u = 0) (hd : D u = 0) (ha : A u = 0) (x : ℝ) :
    20 * (F x)^2 ≤ (x-u)^5 * ∫ v in u..x, (G v)^2 := by
  by_cases he : x = u
  · subst x
    simp [hu]
  have hk (t : ℝ) : HasDerivAt (fun v : ℝ => x-v) (-1) t := by
    have hc : HasDerivAt (fun _ : ℝ => x) 0 t := hasDerivAt_const t x
    have hi : HasDerivAt (fun v : ℝ => v) 1 t := hasDerivAt_id t
    simpa only [Pi.sub_def, zero_sub] using hc.sub hi
  have hP (t : ℝ) : HasDerivAt
      (fun v => 2 * F v + 2 * ((x-v) * D v) + (x-v)^2 * A v)
      ((x-t)^2 * G t) t := by
    convert (((hF t).const_mul 2).add (((hk t).mul (hD t)).const_mul 2)).add
      (((hk t).pow 2).mul (hA t)) using 1 <;> try simp only [Pi.pow_apply]
    all_goals ring
  have hK (t : ℝ) : HasDerivAt (fun v => (-1/5 : ℝ) * (x-v)^5) ((x-t)^4) t := by
    convert (((hk t).pow 5).const_mul (-1/5 : ℝ)) using 1 <;> ring
  have hcont : Continuous (fun v => (x-v)^2 * G v) := by fun_prop
  have hpow : Continuous (fun v : ℝ => (x-v)^4) := by fun_prop
  have hI : (∫ v in u..x, (x-v)^2 * G v) = 2 * F x := by
    simpa [hu, hd, ha] using intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hP t) (hcont.intervalIntegrable u x)
  have hJ : (∫ v in u..x, (x-v)^4) = (x-u)^5/5 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hK t)
      (hpow.intervalIntegrable u x)]
    ring
  let c := 10 * F x / (x-u)^5
  have hc : c * (x-u)^5 = 10 * F x :=
    div_mul_cancel₀ _ (pow_ne_zero _ (sub_ne_zero.mpr he))
  have h₁ : Continuous (fun v => (G v)^2 - (2*c)*((x-v)^2*G v)) := by fun_prop
  have h₂ : Continuous (fun v => (2*c)*((x-v)^2*G v)) := by fun_prop
  have h₃ : Continuous (fun v => c^2*(x-v)^4) := by fun_prop
  have h₄ : Continuous (fun v => (G v)^2) := by fun_prop
  have hQ : (∫ v in u..x, (G v - c*(x-v)^2)^2) =
      (∫ v in u..x, (G v)^2) - (2*c)*(2*F x) + c^2*((x-u)^5/5) := by
    calc
      _ = ∫ v in u..x, ((G v)^2 - (2*c)*((x-v)^2*G v)) + c^2*(x-v)^4 := by
        apply intervalIntegral.integral_congr
        intro v _
        ring
      _ = _ := by
        rw [intervalIntegral.integral_add (h₁.intervalIntegrable _ _) (h₃.intervalIntegrable _ _),
          intervalIntegral.integral_sub (h₄.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hI, hJ]
  have hs : 0 ≤ (x-u)^5 * ∫ v in u..x, (G v - c*(x-v)^2)^2 := by
    rcases le_total u x with h | h
    · exact mul_nonneg (pow_nonneg (sub_nonneg.mpr h) _)
        (intervalIntegral.integral_nonneg h (fun _ _ => sq_nonneg _))
    · have hneg : (x-u)^5 ≤ 0 := calc
        (x-u)^5 = -((u-x)^5) := by ring
        _ ≤ 0 := neg_nonpos.mpr (pow_nonneg (sub_nonneg.mpr h) _)
      rw [intervalIntegral.integral_symm]
      exact mul_nonneg_of_nonpos_of_nonpos hneg (neg_nonpos.mpr
        (intervalIntegral.integral_nonneg h (fun _ _ => sq_nonneg _)))
  have halg (E : ℝ) : (x-u)^5 * (E - (2*c)*(2*F x) + c^2*((x-u)^5/5)) =
      (x-u)^5 * E - 20*(F x)^2 := by
    calc
      _ = (x-u)^5*E - 4*(c*(x-u)^5)*F x + (c*(x-u)^5)^2/5 := by ring
      _ = _ := by rw [hc]; ring
  rw [hQ, halg] at hs
  exact sub_nonneg.mp hs

theorem cheap_cell_interval {F D A G : ℝ → ℝ}
    (hF : ∀ t, HasDerivAt F (D t) t) (hD : ∀ t, HasDerivAt D (A t) t)
    (hA : ∀ t, HasDerivAt A (G t) t) (hG : Continuous G)
    {a b u r B : ℝ} (hu : u ∈ Icc a b)
    (hf : F u = 0) (hd : D u = 0) (ha : A u = 0)
    (hr : 0 < r) (hw : r ≤ b-a) (hB : (∫ v in a..b, (G v)^2) ≤ B) :
    ∃ l : ℝ, a ≤ l ∧ l+r ≤ b ∧ ∀ x ∈ Icc l (l+r), 20*(F x)^2 ≤ B*r^5 := by
  have hG₂ : Continuous (fun v => (G v)^2) := by fun_prop
  have hseg (s t : ℝ) (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) (hlen : t-s ≤ r) :
      (t-s)^5 * (∫ v in s..t, (G v)^2) ≤ B*r^5 := by
    have hm : (∫ v in s..t, (G v)^2) ≤ (∫ v in a..b, (G v)^2) :=
      intervalIntegral.integral_mono_interval hs hst ht
        (Filter.Eventually.of_forall (fun v => sq_nonneg (G v))) (hG₂.intervalIntegrable _ _)
    rw [mul_comm B]
    exact mul_le_mul (pow_le_pow_left₀ (sub_nonneg.mpr hst) hlen 5) (hm.trans hB)
      (intervalIntegral.integral_nonneg hst (fun _ _ => sq_nonneg _)) (pow_nonneg hr.le _)
  let l := max a (u-r)
  have h₁ : a ≤ l := le_max_left _ _
  have h₂ : u-r ≤ l := le_max_right _ _
  have h₃ : l ≤ u := max_le hu.1 (by linarith)
  have h₄ : l ≤ b-r := max_le (by linarith) (by linarith [hu.2])
  refine ⟨l, h₁, by linarith, ?_⟩
  intro x hx
  obtain ⟨hlx, hxr⟩ := hx
  have h := oriented_taylor_energy hF hD hA hG hf hd ha x
  rcases le_total u x with hux | hxu
  · exact h.trans (hseg u x hu.1 hux (by linarith) (by linarith))
  · have hn : (x-u)^5 = -((u-x)^5) := by ring
    rw [hn, intervalIntegral.integral_symm, neg_mul_neg] at h
    exact h.trans (hseg x u (h₁.trans hlx) hxu hu.2 (by linarith))

private def positiveSide (F A : ℝ → ℝ) : Set ℝ :=
  interior {x | 0 < F x ∨ 0 ≤ F x ∧ 0 < A x}

private theorem side_of_pos {F A : ℝ → ℝ} (hc : Continuous F)
    {u : ℝ} (hu : 0 < F u) : u ∈ positiveSide F A := by
  apply mem_interior_iff_mem_nhds.mpr
  have hh : ∀ᶠ x in 𝓝 u, 0 < F x := hc.continuousAt (Ioi_mem_nhds hu)
  filter_upwards [hh] with x hx
  exact Or.inl hx

private theorem side_of_curvature {F D A : ℝ → ℝ}
    (hF : ∀ t, HasDerivAt F (D t) t) (hD : ∀ t, HasDerivAt D (A t) t)
    (hA : Continuous A) {u : ℝ} (hf : F u = 0) (hd : D u = 0) (ha : 0 < A u) :
    u ∈ positiveSide F A := by
  have hh : ∀ᶠ t in 𝓝 u, 0 < A t := hA.continuousAt (Ioi_mem_nhds ha)
  obtain ⟨d, hdp, hball⟩ := Metric.eventually_nhds_iff.mp hh
  have hpos (t : ℝ) (h₁ : u-d < t) (h₂ : t < u+d) : 0 ≤ A t :=
    (hball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)).le
  apply mem_interior_iff_mem_nhds.mpr
  apply Metric.eventually_nhds_iff.mpr
  refine ⟨d, hdp, ?_⟩
  intro x hx
  refine Or.inr ⟨?_, hball hx⟩
  rw [Real.dist_eq, abs_lt] at hx
  have hprim (t : ℝ) : HasDerivAt (fun v => F v + (x-v)*D v) ((x-t)*A t) t := by
    have hc : HasDerivAt (fun _ : ℝ => x) 0 t := hasDerivAt_const t x
    have hi : HasDerivAt (fun v : ℝ => v) 1 t := hasDerivAt_id t
    have hk : HasDerivAt (fun v : ℝ => x-v) (-1) t := by
      simpa only [Pi.sub_def, zero_sub] using hc.sub hi
    convert (hF t).add (hk.mul (hD t)) using 1 <;> ring
  have hc : Continuous (fun v => (x-v)*A v) := by fun_prop
  have hI : (∫ v in u..x, (x-v)*A v) = F x := by
    simpa [hf, hd] using intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hprim t) (hc.intervalIntegrable u x)
  rw [← hI]
  rcases le_total u x with h | h
  · apply intervalIntegral.integral_nonneg h
    intro t ht
    exact mul_nonneg (sub_nonneg.mpr ht.2)
      (hpos t (by linarith [ht.1]) (by linarith [ht.2, hx.2]))
  · rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_nonneg h
    intro t ht
    exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith [ht.1])
      (hpos t (by linarith [ht.1, hx.1]) (by linarith [ht.2])))

theorem sign_cell_witness {F D A : ℝ → ℝ}
    (hF : ∀ t, HasDerivAt F (D t) t) (hD : ∀ t, HasDerivAt D (A t) t)
    (hA : Continuous A) {a b : ℝ} (hab : a ≤ b) (hop : F a * F b < 0) :
    ∃ u ∈ Ioo a b, F u = 0 ∧ (D u ≠ 0 ∨ A u = 0) := by
  classical
  by_contra hn
  have hroot {x : ℝ} (hx : x ∈ Icc a b) (hz : F x = 0) : D x = 0 ∧ A x ≠ 0 := by
    have hl : a ≠ x := by rintro rfl; simp [hz] at hop
    have hr : x ≠ b := by rintro rfl; simp [hz] at hop
    have hi : x ∈ Ioo a b := ⟨lt_of_le_of_ne hx.1 hl, lt_of_le_of_ne hx.2 hr⟩
    exact ⟨not_not.mp (fun h => hn ⟨x, hi, hz, Or.inl h⟩),
      fun h => hn ⟨x, hi, hz, Or.inr h⟩⟩
  let p := positiveSide F A
  let n := positiveSide (fun t => -F t) (fun t => -A t)
  have hc : Continuous F := continuous_iff_continuousAt.mpr (fun x => (hF x).continuousAt)
  have hp {x} (hx : 0 < F x) : x ∈ p := side_of_pos hc hx
  have hm {x} (hx : F x < 0) : x ∈ n := side_of_pos hc.neg (neg_pos.mpr hx)
  have hcover : Icc a b ⊆ p ∪ n := by
    intro x hx
    rcases lt_trichotomy (F x) 0 with h | h | h
    · exact Or.inr (hm h)
    · obtain ⟨hz, hne⟩ := hroot hx h
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inr (side_of_curvature (fun t => (hF t).neg) (fun t => (hD t).neg)
          hA.neg (by simp [h]) (by simp [hz]) (neg_pos.mpr hlt))
      · exact Or.inl (side_of_curvature hF hD hA h hz hgt)
    · exact Or.inl (hp h)
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hboth : (Icc a b ∩ p).Nonempty ∧ (Icc a b ∩ n).Nonempty := by
    rcases mul_neg_iff.mp hop with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> first
      | exact ⟨⟨a, ha, hp h₁⟩, ⟨b, hb, hm h₂⟩⟩
      | exact ⟨⟨b, hb, hp h₂⟩, ⟨a, ha, hm h₁⟩⟩
  obtain ⟨x, _, hxp, hxn⟩ := isPreconnected_Icc p n isOpen_interior isOpen_interior
    hcover hboth.1 hboth.2
  have hu : 0 < F x ∨ 0 ≤ F x ∧ 0 < A x := interior_subset hxp
  have hv : 0 < -F x ∨ 0 ≤ -F x ∧ 0 < -A x := interior_subset hxn
  rcases hu with h | ⟨h,h'⟩ <;> rcases hv with k | ⟨k,k'⟩ <;> linarith

private theorem count_charged_cells {ι : Type*} (s : Finset ι) (C : ι → Set ℝ)
    (L R : Set ℝ) (e : ℝ → ℝ) (J : ι → Prop) [DecidablePred J]
    {B r : ℝ} (hB : 0 < B) (hr : 0 < r)
    (hm : ∀ i ∈ s, MeasurableSet (C i)) (hL : MeasurableSet L)
    (hdis : (s : Set ι).PairwiseDisjoint C)
    (hfin : ∀ i ∈ s, volume (C i) ≠ ∞)
    (hint : ∀ i ∈ s, IntegrableOn e (C i)) (he : ∀ x, 0 ≤ e x)
    (hc : ∀ i ∈ s, J i → (∃ x ∈ C i, x ∈ R) ∨
      B ≤ ∫ x in C i, e x ∨ r ≤ volume.real (L ∩ C i)) :
    ∃ q : Finset ℝ, (∀ x ∈ q, x ∈ R ∩ (⋃ i ∈ s, C i)) ∧
      ((s.filter J).card : ℝ) - (∫ x in ⋃ i ∈ s, C i, e x) / B -
        volume.real (L ∩ (⋃ i ∈ s, C i)) / r ≤ q.card := by
  classical
  let P (i : ι) := ∃ x ∈ C i, x ∈ R
  let g := s.filter P
  let f (i : ι) := if h : P i then h.choose else 0
  have hf {i : ι} (hi : P i) : f i ∈ C i ∧ f i ∈ R := by
    simpa [f, hi] using hi.choose_spec
  have hinj : Set.InjOn f (g : Set ι) := by
    intro i hi j hj hij
    obtain ⟨his, hip⟩ := Finset.mem_filter.mp hi
    obtain ⟨hjs, hjp⟩ := Finset.mem_filter.mp hj
    by_contra hne
    exact Set.disjoint_left.mp (hdis his hjs hne) (hf hip).1 (hij ▸ (hf hjp).1)
  have hcard : (g.image f).card = g.card := Finset.card_image_of_injOn hinj
  refine ⟨g.image f, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨his, hip⟩ := Finset.mem_filter.mp hi
    exact ⟨(hf hip).2, mem_iUnion₂.mpr ⟨i, his, (hf hip).1⟩⟩
  let E i := ∫ x in C i, e x
  let V i := volume.real (L ∩ C i)
  have hE : ∀ i, 0 ≤ E i := fun i => integral_nonneg he
  have hV : ∀ i, 0 ≤ V i := fun i => ENNReal.toReal_nonneg
  have h1 (i) (hi : i ∈ s) :
      (if J i then (1 : ℝ) else 0) ≤ (if P i then 1 else 0) + E i / B + V i / r := by
    have h₁ := div_nonneg (hE i) hB.le
    have h₂ := div_nonneg (hV i) hr.le
    by_cases hj : J i
    · simp only [if_pos hj]
      by_cases hp : P i
      · simp only [if_pos hp]
        linarith
      · simp only [if_neg hp, zero_add]
        rcases hc i hi hj with h | h | h
        · exact (hp h).elim
        · have hb : 1 ≤ E i / B := (le_div_iff₀ hB).mpr (by simpa [E] using h)
          linarith
        · have hv : 1 ≤ V i / r := (le_div_iff₀ hr).mpr (by simpa [V] using h)
          linarith
    · simp only [if_neg hj]
      split_ifs <;> linarith
  have ht := Finset.sum_le_sum h1
  have hg : (∑ i ∈ s, if P i then (1 : ℝ) else 0) = g.card := by simp [g]
  have hj : (∑ i ∈ s, if J i then (1 : ℝ) else 0) = (s.filter J).card := by simp
  have hEs : (∫ x in ⋃ i ∈ s, C i, e x) = ∑ i ∈ s, E i := by
    apply integral_biUnion_finset <;> assumption
  have hdis' : (s : Set ι).PairwiseDisjoint (fun i => L ∩ C i) := by
    intro i hi j hj hne
    exact (hdis hi hj hne).mono inter_subset_right inter_subset_right
  have hmeas : ∀ i ∈ s, MeasurableSet (L ∩ C i) := fun i hi => hL.inter (hm i hi)
  have hfinite : ∀ i ∈ s, volume (L ∩ C i) ≠ ∞ := by
    intro i hi
    exact ne_top_of_le_ne_top (hfin i hi) (measure_mono inter_subset_right)
  have hun : (L ∩ ⋃ i ∈ s, C i) = ⋃ i ∈ s, L ∩ C i := by
    ext x
    simp only [mem_inter_iff, mem_iUnion]
    aesop
  have hmeasure : volume (⋃ i ∈ s, L ∩ C i) = ∑ i ∈ s, volume (L ∩ C i) := by
    apply measure_biUnion_finset <;> assumption
  have hVs : volume.real (L ∩ ⋃ i ∈ s, C i) = ∑ i ∈ s, V i := by
    rw [hun]
    change (volume (⋃ i ∈ s, L ∩ C i)).toReal = _
    rw [hmeasure, ENNReal.toReal_sum hfinite]
    rfl
  simp only [Finset.sum_add_distrib, hg, hj, ← Finset.sum_div] at ht
  rw [hcard, hEs, hVs]
  linarith only [ht]

theorem sign_cells_bound {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    {F D A G : ℝ → ℝ}
    (hF : ∀ t, HasDerivAt F (D t) t) (hD : ∀ t, HasDerivAt D (A t) t)
    (hA : ∀ t, HasDerivAt A (G t) t) (hG : Continuous G)
    {B r : ℝ} (hB : 0 < B) (hr : 0 < r) (hw : ∀ i ∈ s, r ≤ b i - a i)
    (hdis : (s : Set ι).PairwiseDisjoint (fun i => Ioo (a i) (b i))) :
    let U := ⋃ i ∈ s, Ioc (a i) (b i)
    ∃ q : Finset ℝ, (∀ x ∈ q, x ∈ {y : ℝ | F y = 0 ∧ D y ≠ 0} ∩ U) ∧
      ((s.filter (fun i => F (a i) * F (b i) < 0)).card : ℝ) -
        (∫ x in U, (G x)^2) / B -
        volume.real ({x : ℝ | 20*(F x)^2 ≤ B*r^5} ∩ U) / r ≤ q.card := by
  classical
  let C (i : ι) := Ioc (a i) (b i)
  let L := {x : ℝ | 20*(F x)^2 ≤ B*r^5}
  have hdis' : (s : Set ι).PairwiseDisjoint C := by
    intro i hi j hj hne
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    change a i < x ∧ x ≤ b i at hxi
    change a j < x ∧ x ≤ b j at hxj
    have hm : max (a i) (a j) < x := max_lt hxi.1 hxj.1
    obtain ⟨y, hy, hyx⟩ := exists_between hm
    have yi : y ∈ Ioo (a i) (b i) := ⟨(le_max_left _ _).trans_lt hy, hyx.trans_le hxi.2⟩
    have yj : y ∈ Ioo (a j) (b j) := ⟨(le_max_right _ _).trans_lt hy, hyx.trans_le hxj.2⟩
    exact Set.disjoint_left.mp (hdis hi hj hne) yi yj
  have hFc : Continuous F := continuous_iff_continuousAt.mpr (fun x => (hF x).continuousAt)
  have hAc : Continuous A := continuous_iff_continuousAt.mpr (fun x => (hA x).continuousAt)
  have hval : Continuous (fun x => 20*(F x)^2) := by fun_prop
  have hL : MeasurableSet L := (isClosed_le hval continuous_const).measurableSet
  have hG₂ : Continuous (fun x => (G x)^2) := by fun_prop
  have hfin (i : ι) : volume (C i) ≠ ∞ := measure_Ioc_lt_top.ne
  apply count_charged_cells s C L {y : ℝ | F y = 0 ∧ D y ≠ 0} (fun x => (G x)^2)
    (fun i => F (a i) * F (b i) < 0) hB hr (fun _ _ => measurableSet_Ioc) hL
    hdis' (fun i _ => hfin i) (fun _ _ => hG₂.integrableOn_Ioc) (fun x => sq_nonneg (G x))
  intro i hi hs
  have hab : a i ≤ b i := by linarith [hw i hi]
  obtain ⟨u, hu, hf, hwit⟩ := sign_cell_witness hF hD hAc hab hs
  by_cases hd : D u = 0
  · have ha : A u = 0 := hwit.resolve_left (fun hn => hn hd)
    by_cases he : B ≤ ∫ x in C i, (G x)^2
    · exact Or.inr (Or.inl he)
    · apply Or.inr
      apply Or.inr
      have hbudget : (∫ x in a i..b i, (G x)^2) ≤ B := by
        rw [intervalIntegral.integral_of_le hab]
        exact (lt_of_not_ge he).le
      obtain ⟨l, hl, hb, hsmall⟩ := cheap_cell_interval hF hD hA hG
        (show u ∈ Icc (a i) (b i) from ⟨hu.1.le, hu.2.le⟩)
        hf hd ha hr (hw i hi) hbudget
      have hinc : Ioc l (l+r) ⊆ L ∩ C i := by
        intro x hx
        exact ⟨hsmall x ⟨hx.1.le, hx.2⟩, hl.trans_lt hx.1, hx.2.trans hb⟩
      calc
        r = volume.real (Ioc l (l+r)) := by
          rw [measureReal_def, Real.volume_Ioc, show l+r-l = r by ring,
            ENNReal.toReal_ofReal hr.le]
        _ ≤ volume.real (L ∩ C i) := measureReal_mono hinc
          (ne_top_of_le_ne_top (hfin i) (measure_mono inter_subset_right))
  · exact Or.inl ⟨u, ⟨hu.1, hu.2.le⟩, hf, hd⟩

end SpoiledCells
```
