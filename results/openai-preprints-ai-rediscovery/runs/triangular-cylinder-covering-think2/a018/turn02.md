```lean
namespace TiltSlabCertificate

open scoped ENNReal

structure Line where
  slope : ℝ
  intercept : ℝ

def Line.eval (L : Line) (x : ℝ) : ℝ := L.slope * x + L.intercept

private theorem between {L H : Line} {a b x : ℝ} (hab : a < b)
    (ha : L.eval a ≤ H.eval a) (hb : L.eval b ≤ H.eval b)
    (hx : x ∈ Icc a b) : L.eval x ≤ H.eval x := by
  by_contra! h
  have h₁ := mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr ha)
  have h₂ := mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hb)
  have h₃ := mul_pos (sub_pos.mpr hab) (sub_pos.mpr h)
  unfold Line.eval at h₁ h₂ h₃
  nlinarith only [h₁,h₂,h₃]

def panel (a b : ℝ) (L H : Line) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Icc a b ∧ L.eval p.1 ≤ p.2 ∧ p.2 ≤ H.eval p.1}

def price (a b : ℝ) (L H : Line) : ℝ :=
  (b-a) * ((H.eval a - L.eval a) + (H.eval b - L.eval b)) / 2

private theorem panel_meas (a b : ℝ) (L H : Line) :
    MeasurableSet (panel a b L H) := by
  have hc (G : Line) : Continuous (fun p : ℝ × ℝ => G.eval p.1) := by
    unfold Line.eval
    fun_prop
  exact (measurableSet_Icc.preimage measurable_fst).inter
    ((measurableSet_le (hc L).measurable measurable_snd).inter
      (measurableSet_le measurable_snd (hc H).measurable))

theorem volume_panel {a b : ℝ} (hab : a < b) (L H : Line)
    (ha : L.eval a ≤ H.eval a) (hb : L.eval b ≤ H.eval b) :
    volume (panel a b L H) = ENNReal.ofReal (price a b L H) := by
  have hc : Continuous (fun x => H.eval x - L.eval x) := by
    unfold Line.eval
    fun_prop
  have hi : IntegrableOn (fun x => H.eval x - L.eval x) (Icc a b) :=
    hc.continuousOn.integrableOn_Icc
  have hn : 0 ≤ᵐ[volume.restrict (Icc a b)] (fun x => H.eval x - L.eval x) := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := a) (b := b))]
      with x hx using sub_nonneg.mpr (between hab ha hb hx)
  have hcalc : (∫ x in a..b, H.eval x - L.eval x) = price a b L H := by
    calc
      _ = ∫ x in a..b, (H.slope-L.slope)*x^1 + (H.intercept-L.intercept) := by
        apply intervalIntegral.integral_congr
        intro x hx
        unfold Line.eval
        ring
      _ = _ := by
        simp (disch := apply Continuous.intervalIntegrable <;> fun_prop) only
          [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
           integral_pow, intervalIntegral.integral_const, smul_eq_mul]
        unfold price Line.eval
        ring
  calc
    volume (panel a b L H) =
        ∫⁻ x : ℝ, volume (Prod.mk x ⁻¹' panel a b L H) :=
      Measure.prod_apply (panel_meas _ _ _ _)
    _ = ∫⁻ x : ℝ, (Icc a b).indicator (fun z => ENNReal.ofReal (H.eval z - L.eval z)) x := by
      apply lintegral_congr
      intro x
      by_cases hx : x ∈ Icc a b
      · have he : Prod.mk x ⁻¹' panel a b L H = Icc (L.eval x) (H.eval x) := by
          ext y
          change (x ∈ Icc a b ∧ L.eval x ≤ y ∧ y ≤ H.eval x) ↔ _
          simp [hx, Set.mem_Icc]
        rw [he, Real.volume_Icc, Set.indicator_of_mem hx]
      · have he : Prod.mk x ⁻¹' panel a b L H = ∅ := by
          ext y
          change (x ∈ Icc a b ∧ L.eval x ≤ y ∧ y ≤ H.eval x) ↔ False
          simp [hx]
        rw [he, measure_empty, Set.indicator_of_notMem hx]
    _ = ENNReal.ofReal (price a b L H) := by
      rw [lintegral_indicator measurableSet_Icc,
        ← ofReal_integral_eq_lintegral_ofReal hi hn, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hab.le, hcalc]

structure Window where
  k : ℝ
  l : ℝ
  s₀ : ℝ
  s₁ : ℝ
  t₀ : ℝ
  t₁ : ℝ

def Window.hits (w : Window) (x s t : ℝ) : Prop :=
  s - w.k*x ∈ Icc w.s₀ w.s₁ ∧ t - w.l*x ∈ Icc w.t₀ w.t₁

def Window.fitsAt (w : Window) (L H M N : Line) (x : ℝ) : Prop :=
  (Line.mk w.k w.s₀).eval x ≤ L.eval x ∧
  H.eval x ≤ (Line.mk w.k w.s₁).eval x ∧
  (Line.mk w.l w.t₀).eval x ≤ M.eval x ∧
  N.eval x ≤ (Line.mk w.l w.t₁).eval x

private theorem hits_between {w : Window} {a b x s t : ℝ} {L H M N : Line}
    (hab : a < b) (ha : w.fitsAt L H M N a) (hb : w.fitsAt L H M N b)
    (hx : x ∈ Icc a b) (hs : s ∈ Icc (L.eval x) (H.eval x))
    (ht : t ∈ Icc (M.eval x) (N.eval x)) : w.hits x s t := by
  obtain ⟨a₁,a₂,a₃,a₄⟩ := ha
  obtain ⟨b₁,b₂,b₃,b₄⟩ := hb
  have h₁ := (between hab a₁ b₁ hx).trans hs.1
  have h₂ := hs.2.trans (between hab a₂ b₂ hx)
  have h₃ := (between hab a₃ b₃ hx).trans ht.1
  have h₄ := ht.2.trans (between hab a₄ b₄ hx)
  simp only [Line.eval] at h₁ h₂ h₃ h₄
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private theorem bracket (g : ℕ → ℝ) (z : ℝ) (h₀ : g 0 ≤ z) :
    ∀ n : ℕ, 0 < n → z ≤ g n → ∃ i : Fin n, z ∈ Icc (g i.val) (g (i.val+1))
  | 0, hn, _ => (Nat.lt_irrefl _ hn).elim
  | n+1, _, hN => by
    by_cases h : g n ≤ z
    · exact ⟨⟨n, Nat.lt_succ_self _⟩,h,hN⟩
    · have hp : 0 < n := by
        by_contra! he
        have hn : n = 0 := by omega
        exact h (hn ▸ h₀)
      obtain ⟨i,hi⟩ := bracket g z h₀ n hp (le_of_not_ge h)
      exact ⟨⟨i.val,Nat.lt_trans i.isLt (Nat.lt_succ_self _)⟩,hi⟩

def rail {d r : ℕ} (X : ℕ → ℝ) (S : Fin d → ℕ → Line)
    (I : Fin d → Finset (Fin r)) : Set (ℝ × ℝ) :=
  ⋃ q : Fin d, ⋃ i : ↥(I q),
    panel (X q.val) (X (q.val+1)) (S q i.val.val) (S q (i.val.val+1))

noncomputable def railPrice {d r : ℕ} (X : ℕ → ℝ) (S : Fin d → ℕ → Line)
    (I : Fin d → Finset (Fin r)) : ℝ≥0∞ :=
  ∑ q : Fin d, ∑ i : ↥(I q),
    ENNReal.ofReal (price (X q.val) (X (q.val+1)) (S q i.val.val) (S q (i.val.val+1)))

def ordered {d r : ℕ} (X : ℕ → ℝ) (S : Fin d → ℕ → Line)
    (I : Fin d → Finset (Fin r)) : Prop :=
  ∀ q (i : Fin r), i ∈ I q → ∀ x ∈ ({X q.val, X (q.val+1)} : Set ℝ),
    (S q i.val).eval x ≤ (S q (i.val+1)).eval x

private theorem rail_volume {d r : ℕ} (X : ℕ → ℝ) (S : Fin d → ℕ → Line)
    (I : Fin d → Finset (Fin r)) (hX : ∀ q : Fin d, X q.val < X (q.val+1))
    (ho : ordered X S I) :
    MeasurableSet (rail X S I) ∧ volume (rail X S I) ≤ railPrice X S I := by
  classical
  let P (q : Fin d) (i : ↥(I q)) :=
    panel (X q.val) (X (q.val+1)) (S q i.val.val) (S q (i.val.val+1))
  constructor
  · exact MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun i => panel_meas _ _ _ _
  · calc
      volume (rail X S I) ≤ ∑' q, volume (⋃ i, P q i) := measure_iUnion_le _
      _ = ∑ q, volume (⋃ i, P q i) := tsum_fintype _
      _ ≤ ∑ q, ∑ i, volume (P q i) := by
        apply Finset.sum_le_sum
        intro q _
        simpa only [tsum_fintype] using (measure_iUnion_le (μ := volume) (P q))
      _ = railPrice X S I := by
        apply Finset.sum_congr rfl
        intro q _
        apply Finset.sum_congr rfl
        intro i _
        exact volume_panel (hX q) _ _ (ho q i.val i.property _ (by simp))
          (ho q i.val i.property _ (by simp))

/-- A finite certificate constructing both closed-panel rail bases. The only
coverage tests for a tilted window are at the two ends of each slab. The
result covers the entire solid, including its mesh faces, and bounds the
two rail areas by finite trapezoid sums. -/
theorem finite_window_completion {d r c n : ℕ} (hd : 0 < d) (hr : 0 < r) (hc : 0 < c)
    (X : ℕ → ℝ) (S T : Fin d → ℕ → Line) (I : Fin d → Finset (Fin r))
    (J : Fin d → Finset (Fin c)) (w : Fin n → Window)
    (hX : ∀ q : Fin d, X q.val < X (q.val+1)) (hS : ordered X S I) (hT : ordered X T J)
    (L H M N : Line)
    (hbox : ∀ q : Fin d, ∀ x ∈ ({X q.val, X (q.val+1)} : Set ℝ),
      (S q 0).eval x ≤ L.eval x ∧ H.eval x ≤ (S q r).eval x ∧
      (T q 0).eval x ≤ M.eval x ∧ N.eval x ≤ (T q c).eval x)
    (hcut : ∀ q (i : Fin r) (j : Fin c), i ∈ I q ∨ j ∈ J q ∨
      ∃ k : Fin n, ∀ x ∈ ({X q.val, X (q.val+1)} : Set ℝ),
        (w k).fitsAt (S q i.val) (S q (i.val+1)) (T q j.val) (T q (j.val+1)) x) :
    ∃ R C : Set (ℝ × ℝ), MeasurableSet R ∧ MeasurableSet C ∧
      volume R + volume C ≤ railPrice X S I + railPrice X T J ∧
      ∀ x ∈ Icc (X 0) (X d), ∀ s ∈ Icc (L.eval x) (H.eval x),
        ∀ t ∈ Icc (M.eval x) (N.eval x),
          (x,s) ∈ R ∨ (x,t) ∈ C ∨ ∃ k : Fin n, (w k).hits x s t := by
  obtain ⟨hR,vR⟩ := rail_volume X S I hX hS
  obtain ⟨hC,vC⟩ := rail_volume X T J hX hT
  refine ⟨rail X S I, rail X T J,hR,hC,add_le_add vR vC,?_⟩
  intro x hx s hs t ht
  obtain ⟨q,hq⟩ := bracket X x hx.1 d hd hx.2
  obtain ⟨a₁,a₂,a₃,a₄⟩ := hbox q _ (Set.mem_insert _ _)
  obtain ⟨b₁,b₂,b₃,b₄⟩ := hbox q (X (q.val+1)) (by simp)
  have h := hX q
  obtain ⟨i,hi⟩ := bracket (fun v => (S q v).eval x) s
    ((between h a₁ b₁ hq).trans hs.1) r hr (hs.2.trans (between h a₂ b₂ hq))
  obtain ⟨j,hj⟩ := bracket (fun v => (T q v).eval x) t
    ((between h a₃ b₃ hq).trans ht.1) c hc (ht.2.trans (between h a₄ b₄ hq))
  rcases hcut q i j with hI | hJ | ⟨k,hk⟩
  · exact Or.inl (Set.mem_iUnion.mpr ⟨q,Set.mem_iUnion.mpr ⟨⟨i,hI⟩,hq,hi⟩⟩)
  · exact Or.inr (Or.inl (Set.mem_iUnion.mpr ⟨q,Set.mem_iUnion.mpr ⟨⟨j,hJ⟩,hq,hj⟩⟩))
  · exact Or.inr (Or.inr ⟨k,hits_between h (hk _ (by simp)) (hk _ (by simp)) hq hi hj⟩)

end TiltSlabCertificate
```
