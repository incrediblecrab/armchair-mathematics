```lean
def pmClip (v a : ℝ) : ℝ := max (-a) (min v a)

theorem pmClip_fix {v a : ℝ} (h : |v| ≤ a) : pmClip v a = v := by
  rw [pmClip, min_eq_left (abs_le.mp h).2, max_eq_right (abs_le.mp h).1]

theorem pmClip_radius (v a b d : ℝ) (h₁ : a-b ≤ d) (h₂ : b-a ≤ d) :
    |pmClip v a - pmClip v b| ≤ d := by
  rw [abs_le]
  simp only [pmClip, max_def, min_def]
  split_ifs <;> constructor <;> linarith

theorem pm_pair_clip (q q' u u' T : ℝ) (hT : 0 ≤ T) :
    (if |q| ≤ |u| ∧ |(q-q')/2| ≤ T then ((q-q')/2)^2 else 0) ≤
      ((q-q')/2) * (pmClip q (|u|+2*T) - pmClip q' (|u'|+2*T))/2 +
      |(q-q')/2| * |u-u'|/2 := by
  let z := (q-q')/2
  let a := |u|+2*T
  let a' := |u'|+2*T
  have huv : |u| ≤ |u-u'| + |u'| := by
    simpa only [sub_add_cancel] using abs_add_le (u-u') u'
  have hvu : |u'| ≤ |u-u'| + |u| := by
    simpa only [sub_add_cancel, abs_sub_comm u' u] using abs_add_le (u'-u) u
  have hc : z * (pmClip q' a' - pmClip q' a) ≤ |z| * |u-u'| := by
    calc
      _ ≤ |z * (pmClip q' a' - pmClip q' a)| := le_abs_self _
      _ = _ * |pmClip q' a' - pmClip q' a| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pmClip_radius q' a' a |u-u'| (by dsimp only [a,a']; linarith)
          (by dsimp only [a,a']; linarith)) (abs_nonneg _)
  have mono {v w : ℝ} (h : v ≤ w) : pmClip v a ≤ pmClip w a := by
    unfold pmClip
    gcongr
  have base : (if |q| ≤ |u| ∧ |z| ≤ T then z^2 else 0) ≤
      z * (pmClip q a - pmClip q' a)/2 := by
    by_cases h : |q| ≤ |u| ∧ |z| ≤ T
    · have hq : |q| ≤ a := by dsimp only [a]; linarith [h.1]
      have hq' : |q'| ≤ a := by
        obtain ⟨hl,hh⟩ := abs_le.mp h.1
        obtain ⟨zl,zh⟩ := abs_le.mp h.2
        dsimp only [z] at zl zh
        dsimp only [a]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      rw [if_pos h, pmClip_fix hq, pmClip_fix hq']
      exact le_of_eq (by dsimp only [z]; ring)
    · rw [if_neg h]
      by_cases hqq : q' ≤ q
      · exact div_nonneg (mul_nonneg (by dsimp only [z]; linarith)
          (sub_nonneg.mpr (mono hqq))) (by norm_num)
      · exact div_nonneg (mul_nonneg_of_nonpos_of_nonpos (by dsimp only [z]; linarith)
          (sub_nonpos.mpr (mono (le_of_not_ge hqq)))) (by norm_num)
  change (if |q| ≤ |u| ∧ |z| ≤ T then z^2 else 0) ≤
    z * (pmClip q a - pmClip q' a')/2 + |z|*|u-u'|/2
  linarith only [base, hc]

def pmHalfJump {X : Type*} (q : X → ℝ) (e : X ≃ X) (x : X) : ℝ :=
  (q x - q (e x))/2

theorem pm_leaf_crossing_flux {X I : Type*} [Fintype X] [Fintype I]
    (e : I → X ≃ X) (he : ∀ i x, e i (e i x) = x)
    (q u : X → ℝ) (T : ℝ) (hT : 0 ≤ T) :
    (∑ x, ∑ i, if |q x| ≤ |u x| ∧ |pmHalfJump q (e i) x| ≤ T
      then (pmHalfJump q (e i) x)^2 else 0) ≤
      (∑ x, (∑ i, pmHalfJump q (e i) x) * pmClip (q x) (|u x|+2*T)) +
      ∑ x, ∑ i, |pmHalfJump q (e i) x| * |u x-u (e i x)|/2 := by
  classical
  let d (i : I) (x : X) := pmHalfJump q (e i) x
  let F (x : X) := pmClip (q x) (|u x|+2*T)
  have ex (i : I) : (∑ x, d i x * (F x - F (e i x))/2) = ∑ x, d i x * F x := by
    have hd (x : X) : d i (e i x) = -(d i x) := by
      simp only [d, pmHalfJump, he]
      ring
    have h := Equiv.sum_comp (e i) (fun x => d i x * F x)
    change (∑ x, d i (e i x) * F (e i x)) = ∑ x, d i x * F x at h
    simp only [hd, neg_mul, Finset.sum_neg_distrib] at h
    simp only [mul_sub, ← Finset.sum_div, Finset.sum_sub_distrib]
    linarith only [h]
  have hx : (∑ x, ∑ i, d i x * (F x - F (e i x))/2) =
      ∑ x, (∑ i, d i x) * F x := by
    calc
      _ = ∑ i, ∑ x, d i x * (F x - F (e i x))/2 := Finset.sum_comm
      _ = ∑ i, ∑ x, d i x * F x := Finset.sum_congr rfl fun i _ => ex i
      _ = ∑ x, ∑ i, d i x * F x := Finset.sum_comm
      _ = _ := by simp only [Finset.sum_mul]
  calc
    _ ≤ ∑ x, ∑ i, (d i x * (F x - F (e i x))/2 + |d i x| * |u x-u (e i x)|/2) :=
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun i _ =>
        pm_pair_clip (q x) (q (e i x)) (u x) (u (e i x)) T hT
    _ = _ := by simp only [Finset.sum_add_distrib, hx, d, F]
```
