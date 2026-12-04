```lean
abbrev RepairChart := Fin 3 → ℝ

private def repairRail (l r t : ℝ) : RepairChart := ![(1-t)*l, t*r, t]

private theorem repair_factor (x k : ℝ) (h : |x| ≤ k) :
    ∃ d : ℝ, |d| ≤ 1 ∧ k*d = x := by
  have hk := (abs_nonneg x).trans h
  rcases eq_or_lt_of_le hk with he | hp
  · have hx := abs_le.mp h
    exact ⟨0, by norm_num, by linarith [hx.1, hx.2, mul_zero k]⟩
  · refine ⟨x/k, ?_, ?_⟩
    · rw [abs_div, abs_of_pos hp, div_le_iff₀ hp, one_mul]
      exact h
    · field_simp

private theorem repair_param (z : RepairChart)
    (hx : |z 0| ≤ 1-z 2) (hy : |z 1| ≤ z 2) :
    ∃ l r : ℝ, |l| ≤ 1 ∧ |r| ≤ 1 ∧ repairRail l r (z 2) = z := by
  obtain ⟨l,hl,el⟩ := repair_factor _ _ hx
  obtain ⟨r,hr,er⟩ := repair_factor _ _ hy
  refine ⟨l,r,hl,hr,?_⟩
  funext i
  fin_cases i
  · exact el
  · exact er
  · rfl

open Filter Topology in
private theorem repair_endpoint_limit (S : Set RepairChart) (hS : IsClosed S)
    (p v : RepairChart)
    (h : ∀ s : ℝ, 0 < s → s < 1 → (1-s) • p + s • v ∈ S) : p ∈ S := by
  let f (s : ℝ) := (1-s) • p + s • v
  have hf : Continuous f := by dsimp [f]; fun_prop
  have ht : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 p) := by
    simpa [f] using (hf.tendsto 0).mono_left nhdsWithin_le_nhds
  apply hS.mem_of_tendsto ht
  have hh : ∀ᶠ s : ℝ in 𝓝[>] 0, s < 1 :=
    (eventually_lt_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hh] with s h₀ h₁
  exact h s h₀ h₁

theorem repair_trimmed_seed_alternatives
    (K D : Set RepairChart) (hK : Convex ℝ K) (hD : Convex ℝ D) (hcl : IsClosed D)
    (seed : ∀ z : RepairChart, |z 0| ≤ 1-z 2 → |z 1| ≤ z 2 → z ∈ K)
    (a b : ℝ) (ha : a < 1/2) (hb : 1/2 < b)
    (cover : ∀ z ∈ K, (|z 1| ≤ z 2 ∧ z 2 ≤ a) ∨
      (|z 0| ≤ 1-z 2 ∧ b ≤ z 2) ∨ z ∈ D) :
    (∀ z ∈ K, |z 0| ≤ 1-z 2 ∧ |z 1| ≤ z 2) ∨
    (∀ z ∈ K, (|z 1| ≤ z 2 ∧ z 2 ≤ a) ∨ z ∈ D) ∨
    (∀ z ∈ K, (|z 0| ≤ 1-z 2 ∧ b ≤ z 2) ∨ z ∈ D) ∨
    (∀ z : RepairChart, |z 0| ≤ 1-z 2 → |z 1| ≤ z 2 → z ∈ D) := by
  have railK (l r t : ℝ) (hl : |l| ≤ 1) (hr : |r| ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1) :
      repairRail l r t ∈ K := by
    apply seed
    · change |(1-t)*l| ≤ 1-t
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr ht')]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr ht')
    · change |t*r| ≤ t
      rw [abs_mul, abs_of_nonneg ht]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hr ht
  have mid (l r : ℝ) (hl : |l| ≤ 1) (hr : |r| ≤ 1) : repairRail l r (1/2) ∈ D := by
    rcases cover _ (railK l r (1/2) hl hr (by norm_num) (by norm_num)) with h | h | h
    · exact (ha.not_ge (show 1/2 ≤ a from h.2)).elim
    · exact (hb.not_ge (show b ≤ 1/2 from h.2)).elim
    · exact h
  have bot (v : RepairChart) (hv : v ∈ K) (bad : v 2 < |v 1|)
      (l r : ℝ) (hl : |l| ≤ 1) (hr : |r| ≤ 1) : repairRail l r 0 ∈ D := by
    let p := repairRail l r 0
    have hp : p ∈ K := railK l r 0 hl hr (by norm_num) (by norm_num)
    have hS : IsClosed ({z : RepairChart | b ≤ z 2} ∪ D) :=
      (isClosed_le continuous_const (continuous_apply (2 : Fin 3))).union hcl
    have H := repair_endpoint_limit _ hS p v (by
      intro s hs hs'
      have hz := hK hp hv (sub_nonneg.mpr hs'.le) hs.le (by ring)
      rcases cover _ hz with h | h | h
      · have hh := h.1
        change |(1-s)*(0*r) + s*v 1| ≤ (1-s)*0 + s*v 2 at hh
        simp only [zero_mul, mul_zero, zero_add, abs_mul, abs_of_pos hs] at hh
        exact ((mul_lt_mul_of_pos_left bad hs).not_ge hh).elim
      · exact Or.inl h.2
      · exact Or.inr h)
    rcases H with h | h
    · change b ≤ 0 at h
      linarith
    · exact h
  have top (v : RepairChart) (hv : v ∈ K) (bad : 1-v 2 < |v 0|)
      (l r : ℝ) (hl : |l| ≤ 1) (hr : |r| ≤ 1) : repairRail l r 1 ∈ D := by
    let p := repairRail l r 1
    have hp : p ∈ K := railK l r 1 hl hr (by norm_num) (by norm_num)
    have hS : IsClosed ({z : RepairChart | z 2 ≤ a} ∪ D) :=
      (isClosed_le (continuous_apply (2 : Fin 3)) continuous_const).union hcl
    have H := repair_endpoint_limit _ hS p v (by
      intro s hs hs'
      have hz := hK hp hv (sub_nonneg.mpr hs'.le) hs.le (by ring)
      rcases cover _ hz with h | h | h
      · exact Or.inl h.2
      · have hh := h.1
        change |(1-s)*((1-1)*l) + s*v 0| ≤ 1-((1-s)*1 + s*v 2) at hh
        simp only [sub_self, zero_mul, mul_zero, zero_add, mul_one, abs_mul, abs_of_pos hs] at hh
        nlinarith only [hh, mul_lt_mul_of_pos_left bad hs]
      · exact Or.inr h)
    rcases H with h | h
    · change 1 ≤ a at h
      linarith
    · exact h
  have mix (l r t w α β : ℝ) (ht : repairRail l r t ∈ D) (hw : repairRail l r w ∈ D)
      (hα : 0 ≤ α) (hβ : 0 ≤ β) (hs : α+β=1) : repairRail l r (α*t+β*w) ∈ D := by
    have he : α • repairRail l r t + β • repairRail l r w = repairRail l r (α*t+β*w) := by
      rw [show α=1-β by linarith only [hs]]
      funext i
      fin_cases i <;> simp [repairRail, Pi.smul_apply, smul_eq_mul] <;> ring
    exact he ▸ hD ht hw hα hβ hs
  by_cases X : ∀ z ∈ K, |z 0| ≤ 1-z 2
  · by_cases Y : ∀ z ∈ K, |z 1| ≤ z 2
    · exact Or.inl fun z hz => ⟨X z hz,Y z hz⟩
    · push_neg at Y
      obtain ⟨v,hv,hv'⟩ := Y
      right; right; left
      intro z hz
      rcases cover z hz with h | h | h
      · right
        obtain ⟨l,r,hl,hr,he⟩ := repair_param z (X z hz) h.1
        have ht := (abs_nonneg _).trans h.1
        have H := mix l r 0 (1/2) (1-2*z 2) (2*z 2) (bot v hv hv' l r hl hr)
          (mid l r hl hr) (by linarith [h.2]) (by positivity) (by ring)
        rwa [show (1-2*z 2)*0+(2*z 2)*(1/2)=z 2 by ring, he] at H
      · exact Or.inl h
      · exact Or.inr h
  · push_neg at X
    obtain ⟨w,hw,hw'⟩ := X
    by_cases Y : ∀ z ∈ K, |z 1| ≤ z 2
    · right; left
      intro z hz
      rcases cover z hz with h | h | h
      · exact Or.inl h
      · right
        obtain ⟨l,r,hl,hr,he⟩ := repair_param z h.1 (Y z hz)
        have ht := (abs_nonneg _).trans h.1
        have H := mix l r (1/2) 1 (2-2*z 2) (2*z 2-1) (mid l r hl hr)
          (top w hw hw' l r hl hr) (by linarith) (by linarith [h.2]) (by ring)
        rwa [show (2-2*z 2)*(1/2)+(2*z 2-1)*1=z 2 by ring, he] at H
      · exact Or.inr h
    · push_neg at Y
      obtain ⟨v,hv,hv'⟩ := Y
      right; right; right
      intro z hx hy
      obtain ⟨l,r,hl,hr,he⟩ := repair_param z hx hy
      have H := mix l r 0 1 (1-z 2) (z 2) (bot v hv hv' l r hl hr)
        (top w hw hw' l r hl hr) ((abs_nonneg _).trans hx) ((abs_nonneg _).trans hy) (by ring)
      rwa [show (1-z 2)*0+z 2*1=z 2 by ring, he] at H
```
