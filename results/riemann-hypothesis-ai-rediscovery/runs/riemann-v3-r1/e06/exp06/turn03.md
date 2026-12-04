```lean
open scoped ComplexConjugate

theorem hardy_pair_kernel_energy {a : ℂ} (ha : ‖a‖ < 1) (hne : a ≠ conj a) :
    ∃ x y : ℂ, HasSum (fun n : ℕ =>
      ‖(if n = 0 then (1 : ℂ) else 0) - x * a^n - y * (conj a)^n‖^2) (‖a‖^4) := by
  let b := conj a
  have hb : ‖b‖ = ‖a‖ := Complex.norm_conj _
  have small (z w : ℂ) (hz : ‖z‖ = ‖a‖) (hw : ‖w‖ = ‖a‖) : ‖z*w‖ < 1 := by
    rw [norm_mul, hz, hw]
    nlinarith only [mul_pos (sub_pos.mpr ha) (show 0 < 1 + ‖a‖ by positivity)]
  have den (z : ℂ) (hz : ‖z‖ < 1) : 1 - z ≠ 0 := by
    intro he
    rw [← sub_eq_zero.mp he, norm_one] at hz
    exact lt_irrefl _ hz
  have ht := den _ (small a b rfl hb)
  have haa : 1 - a^2 ≠ 0 := by simpa only [pow_two] using den _ (small a a rfl rfl)
  have hbb : 1 - b^2 ≠ 0 := by simpa only [pow_two] using den _ (small b b hb hb)
  have hab : a ≠ b := hne
  have schur : ∃ x y : ℂ,
      x / (1-a*b) + y / (1-b^2) = 1 ∧
      x / (1-a^2) + y / (1-a*b) = 1 ∧ 1 - (x+y) = (a*b)^2 := by
    refine ⟨(1-a*b)*b*(a^2-1)/(a-b), (1-a*b)*a*(1-b^2)/(a-b), ?_, ?_, ?_⟩ <;>
      field_simp [sub_ne_zero.mpr hab, ht, haa, hbb] <;> ring
  obtain ⟨x, y, hxb, hxa, hxy⟩ := schur
  let δ : ℕ → ℂ := fun n => if n = 0 then 1 else 0
  let v : ℕ → ℂ := fun n => δ n - x*a^n - y*b^n
  have spike (f : ℕ → ℂ) : HasSum (fun n => δ n * f n) (f 0) := by
    have H : HasSum (fun n => δ n * f n) (δ 0 * f 0) :=
      hasSum_single 0 (fun n hn => by simp [δ, hn])
    simpa [δ] using H
  have kernel (z w t : ℂ) (hz : ‖z‖ = ‖a‖) (hw : ‖w‖ = ‖a‖) :
      HasSum (fun n : ℕ => t*z^n*w^n) (t/(1-z*w)) := by
    simpa only [mul_pow, mul_assoc, div_eq_mul_inv] using
      (hasSum_geometric_of_norm_lt_one (small z w hz hw)).mul_left t
  have vanish (w : ℂ) (hw : ‖w‖ = ‖a‖)
      (he : x/(1-a*w) + y/(1-b*w) = 1) :
      HasSum (fun n => v n * w^n) 0 := by
    have H : HasSum (fun n => v n * w^n) (1-x/(1-a*w)-y/(1-b*w)) := by
      simpa only [v, sub_mul, pow_zero] using
        (((spike (fun n => w^n)).sub (kernel a w x rfl hw)).sub (kernel b w y hb hw))
    rwa [show 1-x/(1-a*w)-y/(1-b*w) = 0 by linear_combination -he] at H
  have va := vanish a rfl (by rw [← pow_two, mul_comm b a]; exact hxa)
  have vb := vanish b hb (by simpa only [pow_two] using hxb)
  have conjv (n : ℕ) : conj (v n) = δ n - conj x*b^n - conj y*a^n := by
    have hδ : conj (δ n) = δ n := by by_cases h : n = 0 <;> simp [δ, h]
    simp only [v, b, map_sub, map_mul, map_pow, hδ, Complex.conj_conj]
  have prodv (n : ℕ) : v n * conj (v n) =
      δ n * v n - conj x * (v n * b^n) - conj y * (v n * a^n) := by
    rw [conjv]; ring
  have H : HasSum (fun n => v n * conj (v n)) (v 0) := by
    simp_rw [prodv]
    simpa only [mul_zero, sub_zero] using
      (((spike v).sub (vb.mul_left (conj x))).sub (va.mul_left (conj y)))
  have v0 : v 0 = ((‖a‖^4 : ℝ) : ℂ) := calc
    v 0 = 1-(x+y) := by simp [v, δ] <;> ring
    _ = (a*b)^2 := hxy
    _ = _ := by dsimp only [b]; rw [Complex.mul_conj, ← Complex.sq_norm]; push_cast; ring
  have HR : HasSum (fun n => (v n * conj (v n)).re) (v 0).re := Complex.reCLM.hasSum H
  refine ⟨x, y, ?_⟩
  change HasSum (fun n => ‖v n‖^2) (‖a‖^4)
  simpa only [Complex.mul_conj, v0, Complex.ofReal_re, ← Complex.sq_norm] using HR

theorem hardy_fit_dual (c v : ℕ → ℂ) {E K : ℝ} {S : ℂ}
    (hE : ∀ N, (∑ k ∈ Finset.range N, ‖c k‖ ^ 2) ≤ E)
    (hK : HasSum (fun k => ‖v k‖ ^ 2) K)
    (hS : HasSum (fun k => c k * v k) S) :
    ‖S‖ ^ 2 ≤ E * K := by
  have hN (N : ℕ) :
      ‖∑ k ∈ Finset.range N, c k * v k‖ ^ 2 ≤
        E * ∑ k ∈ Finset.range N, ‖v k‖ ^ 2 := by
    have h := norm_sum_le (Finset.range N) (fun k => c k * v k)
    simp only [norm_mul] at h
    calc
      _ ≤ (∑ k ∈ Finset.range N, ‖c k‖ * ‖v k‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h 2
      _ ≤ _ := (Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N)
        (fun k => ‖c k‖) (fun k => ‖v k‖)).trans
        (mul_le_mul_of_nonneg_right (hE N)
          (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
  exact le_of_tendsto_of_tendsto' (hS.tendsto_sum_nat.norm.pow 2)
    (tendsto_const_nhds.mul hK.tendsto_sum_nat) hN

theorem hardy_normalized_pair_gap (f : ℕ → ℂ) {a : ℂ} (ha : ‖a‖ < 1)
    (hne : a ≠ conj a) (hf : f 0 = 1) {B : ℝ}
    (hb : ∀ N, (∑ n ∈ Finset.range N, ‖f n‖ ^ 2) ≤ B)
    (hza : HasSum (fun n : ℕ => f n * a^n) 0)
    (hzb : HasSum (fun n : ℕ => f n * (conj a)^n) 0) :
    1 ≤ B * ‖a‖^4 := by
  obtain ⟨x, y, hK⟩ := hardy_pair_kernel_energy ha hne
  let δ (n : ℕ) : ℂ := if n = 0 then 1 else 0
  let v (n : ℕ) := δ n - x*a^n - y*(conj a)^n
  have h0 : HasSum (fun n => f n * δ n) (f 0 * δ 0) :=
    hasSum_single 0 (fun n hn => by simp [δ, hn])
  have he (n : ℕ) : f n * v n =
      f n * δ n - x * (f n * a^n) - y * (f n * (conj a)^n) := by
    dsimp only [v]; ring
  have hS : HasSum (fun n => f n * v n) 1 := by
    simp_rw [he]
    simpa [hf, δ] using ((h0.sub (hza.mul_left x)).sub (hzb.mul_left y))
  simpa using hardy_fit_dual f v hb hK hS

theorem hardy_fit_pair_zero_gap (c : ℕ → ℂ) {a : ℂ} (ha : ‖a‖ < 1)
    (hne : a ≠ conj a) {E : ℝ}
    (hb : ∀ N, (∑ k ∈ Finset.range N, ‖c k‖ ^ 2) ≤ E)
    (hza : HasSum (fun k : ℕ => c k * a^(k+1)) (-1))
    (hzb : HasSum (fun k : ℕ => c k * (conj a)^(k+1)) (-1)) :
    1 ≤ (1 + E) * ‖a‖^4 := by
  let f (n : ℕ) : ℂ := if n = 0 then 1 else c (n-1)
  have hf : f 0 = 1 := by simp [f]
  have hs (w : ℂ) (hw : HasSum (fun n : ℕ => c n * w^(n+1)) (-1)) :
      HasSum (fun n : ℕ => f n * w^n) 0 := by
    have H : HasSum (fun n : ℕ => f (n+1) * w^(n+1)) (-1) := by simpa [f] using hw
    have h : Summable (fun n : ℕ => f n * w^n) := (summable_nat_add_iff 1).mp H.summable
    have e : (∑' n : ℕ, f n * w^n) = 0 := by
      rw [← h.sum_add_tsum_nat_add 1]
      simp [H.tsum_eq, hf]
    simpa only [e] using h.hasSum
  apply hardy_normalized_pair_gap f ha hne hf _ (hs _ hza) (hs _ hzb)
  intro N
  cases N with
  | zero =>
    have hE : 0 ≤ E := by simpa using hb 0
    simp only [Finset.range_zero, Finset.sum_empty]
    linarith
  | succ N =>
    rw [Finset.sum_range_succ']
    simpa [f] using
      (show (∑ k ∈ Finset.range N, ‖c k‖^2) + 1 ≤ 1 + E by linarith only [hb N])

theorem hardy_pair_cutoff (c : ℕ → ℂ) {a : ℂ} (hne : a ≠ conj a)
    (ha : ‖a‖ ≤ 124 / 125)
    (hb : ∀ N, (∑ k ∈ Finset.range N, ‖c k‖ ^ 2) ≤ 3142211 / 100000000)
    (hza : HasSum (fun k : ℕ => c k * a^(k+1)) (-1)) :
    ¬ HasSum (fun k : ℕ => c k * (conj a)^(k+1)) (-1) := by
  intro hzb
  have hg := hardy_fit_pair_zero_gap c (ha.trans_lt (by norm_num)) hne hb hza hzb
  have hp := pow_le_pow_left₀ (norm_nonneg a) ha 4
  have h := hg.trans (mul_le_mul_of_nonneg_left hp (by norm_num))
  norm_num at h
```
