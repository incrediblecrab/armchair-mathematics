```lean
namespace ClippedVariation

noncomputable section

def clip (d x : ℝ) : ℝ := max (-d) (min d x)

def charge (d x : ℝ) : ℝ := max 0 (d - |x|)

def crossing (p q : ℝ) : ℝ := if p * q < 0 then 1 else 0

theorem charge_nonneg (d x : ℝ) : 0 ≤ charge d x := le_max_left _ _

theorem clip_bounds {d : ℝ} (hd : 0 ≤ d) (x : ℝ) :
    -d ≤ clip d x ∧ clip d x ≤ d :=
  ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private theorem pos_endpoint {d x : ℝ} (hd : 0 ≤ d) (hx : 0 ≤ x) :
    d ≤ clip d x + charge d x := by
  have hm : -d ≤ min d x := le_min (by linarith) (by linarith)
  unfold clip charge
  rw [max_eq_right hm, abs_of_nonneg hx]
  rcases le_total d x with h | h
  · rw [min_eq_left h]
    linarith [le_max_left (0 : ℝ) (d - x)]
  · rw [min_eq_right h]
    linarith [le_max_right (0 : ℝ) (d - x)]

private theorem neg_endpoint {d x : ℝ} (hd : 0 ≤ d) (hx : x ≤ 0) :
    d ≤ -clip d x + charge d x := by
  unfold clip charge
  rw [min_eq_right (hx.trans hd), abs_of_nonpos hx]
  rcases le_total (-d) x with h | h
  · rw [max_eq_right h]
    linarith [le_max_right (0 : ℝ) (d - -x)]
  · rw [max_eq_left h]
    linarith [le_max_left (0 : ℝ) (d - -x)]

theorem edge {d : ℝ} (hd : 0 ≤ d) (p q : ℝ) :
    |clip d p - clip d q| ≤ 2 * d * crossing p q + charge d p + charge d q := by
  obtain ⟨hp₁, hp₂⟩ := clip_bounds hd p
  obtain ⟨hq₁, hq₂⟩ := clip_bounds hd q
  have hwp := charge_nonneg d p
  have hwq := charge_nonneg d q
  by_cases h : p * q < 0
  · rw [crossing, if_pos h, mul_one]
    apply abs_le.mpr
    constructor <;> linarith
  · rw [crossing, if_neg h, mul_zero, zero_add]
    rcases mul_nonneg_iff.mp (le_of_not_gt h) with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · have hp' := pos_endpoint hd hp
      have hq' := pos_endpoint hd hq
      apply abs_le.mpr
      constructor <;> linarith
    · have hp' := neg_endpoint hd hp
      have hq' := neg_endpoint hd hq
      apply abs_le.mpr
      constructor <;> linarith

theorem partition_bound {d : ℝ} (hd : 0 ≤ d) (x : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), |clip d (x i) - clip d (x (i + 1))|) ≤
      2 * d * (∑ i ∈ Finset.range (n + 1), crossing (x i) (x (i + 1))) +
      charge d (x 0) + charge d (x (n + 1)) +
      2 * (∑ i ∈ Finset.range n, charge d (x (i + 1))) := by
  induction n with
  | zero => simpa using edge hd (x 0) (x 1)
  | succ n ih =>
    have he := edge hd (x (n + 1)) (x ((n + 1) + 1))
    simp only [Finset.sum_range_succ] at ih ⊢
    linarith only [ih, he]

private theorem open_root {F : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn F (Icc a b)) (hs : F a * F b < 0) :
    ∃ r ∈ Ioo a b, F r = 0 := by
  have hz : (0 : ℝ) ∈ F '' Icc a b := by
    rcases mul_neg_iff.mp hs with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
      first
      | exact intermediate_value_Icc hab hc ⟨by linarith, by linarith⟩
      | exact intermediate_value_Icc' hab hc ⟨by linarith, by linarith⟩
  obtain ⟨r, hr, hr₀⟩ := hz
  have har : a ≠ r := by rintro rfl; simp [hr₀] at hs
  have hrb : r ≠ b := by rintro rfl; simp [hr₀] at hs
  exact ⟨r, ⟨lt_of_le_of_ne hr.1 har, lt_of_le_of_ne hr.2 hrb⟩, hr₀⟩

theorem crossing_witness (F : ℝ → ℝ) (t : ℕ → ℝ) (ht : Monotone t) (m : ℕ)
    (hc : ∀ i < m, ContinuousOn F (Icc (t i) (t (i + 1))))
    (hd : ∀ i < m, ∀ r ∈ Ioo (t i) (t (i + 1)), deriv F r ≠ 0) :
    ∃ S : Finset ℝ,
      (∀ r ∈ S, r ∈ Ioo (t 0) (t m) ∧ F r = 0 ∧ deriv F r ≠ 0) ∧
      (∑ i ∈ Finset.range m, crossing (F (t i)) (F (t (i + 1)))) = (S.card : ℝ) := by
  classical
  induction m with
  | zero => exact ⟨∅, by simp, by simp⟩
  | succ m ih =>
    obtain ⟨S, hS, hcard⟩ := ih (fun i hi => hc i (Nat.lt_succ_of_lt hi))
      (fun i hi => hd i (Nat.lt_succ_of_lt hi))
    have hstep : t m ≤ t (m + 1) := ht (Nat.le_succ m)
    have hkeep (r : ℝ) (hr : r ∈ S) :
        r ∈ Ioo (t 0) (t (m+1)) ∧ F r = 0 ∧ deriv F r ≠ 0 := by
      obtain ⟨⟨hl, hu⟩, hz, hreg⟩ := hS r hr
      exact ⟨⟨hl, hu.trans_le hstep⟩, hz, hreg⟩
    by_cases h : F (t m) * F (t (m + 1)) < 0
    · obtain ⟨r, hr, hr₀⟩ := open_root hstep (hc m (Nat.lt_succ_self m)) h
      have hnew : r ∉ S := fun hrS => (not_lt_of_ge hr.1.le) (hS r hrS).1.2
      refine ⟨insert r S, ?_, ?_⟩
      · intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact ⟨⟨(ht (Nat.zero_le m)).trans_lt hr.1, hr.2⟩, hr₀,
            hd m (Nat.lt_succ_self m) _ hr⟩
        · exact hkeep y hy
      · rw [Finset.sum_range_succ, hcard]
        simp [crossing, h, hnew]
    · refine ⟨S, hkeep, ?_⟩
      rw [Finset.sum_range_succ, hcard]
      simp [crossing, h]

theorem simple_partition_bound {d : ℝ} (hd : 0 ≤ d)
    (F : ℝ → ℝ) (t : ℕ → ℝ) (ht : Monotone t) (n : ℕ)
    (hc : ∀ i < n + 1, ContinuousOn F (Icc (t i) (t (i+1))))
    (hreg : ∀ i < n + 1, ∀ r ∈ Ioo (t i) (t (i+1)), deriv F r ≠ 0) :
    ∃ S : Finset ℝ,
      (∀ r ∈ S, r ∈ Ioo (t 0) (t (n+1)) ∧ F r = 0 ∧ deriv F r ≠ 0) ∧
      (∑ i ∈ Finset.range (n+1), |clip d (F (t i)) - clip d (F (t (i+1)))|) ≤
        2*d*(S.card : ℝ) + charge d (F (t 0)) + charge d (F (t (n+1))) +
        2*(∑ i ∈ Finset.range n, charge d (F (t (i+1)))) := by
  obtain ⟨S, hS, hcard⟩ := crossing_witness F t ht (n+1) hc hreg
  refine ⟨S, hS, ?_⟩
  rw [← hcard]
  exact partition_bound hd (fun i => F (t i)) n

end
end ClippedVariation
```
