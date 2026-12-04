```lean
namespace SingletonRepair

/-- An integral change to the singleton coefficients. If its entries sum to
zero, it preserves both the objective and odd integrality at every vertex. -/
noncomputable def patch {ι : Type*} [Fintype ι] (g : Cube ι → ℝ)
    (v : ι → ℤ) (x : Cube ι) : ℝ :=
  g x + ∑ i, (v i : ℝ) * character {i} x

private theorem coeff_patch {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : Cube ι → ℝ) (v : ι → ℤ) (s : Finset ι) :
    fourierCoeff (patch g v) s = fourierCoeff g s +
      ∑ i, if ({i} : Finset ι) = s then (v i : ℝ) else 0 := by
  classical
  have add (a b : Cube ι → ℝ) :
      fourierCoeff (fun x => a x + b x) s = fourierCoeff a s + fourierCoeff b s := by
    simp only [coeffAvg (inferInstance : Fintype (Cube ι)), average, add_mul,
      Finset.sum_add_distrib, mul_add]
  unfold patch
  rw [add, pack_coeff_sum]
  simp only [pack_coeff_scale, pack_coeff_ch, mul_ite, mul_one, mul_zero]

private theorem odd_patch {ι : Type*} [Fintype ι] (g : Cube ι → ℝ)
    (hg : ∀ x, ∃ k : ℤ, g x = 2 * (k : ℝ) + 1)
    (v : ι → ℤ) (hv : ∑ i, v i = 0) (x : Cube ι) :
    ∃ k : ℤ, patch g v x = 2 * (k : ℝ) + 1 := by
  classical
  obtain ⟨k, hk⟩ := hg x
  let b (i : ι) : ℤ := if x i then -v i else 0
  have he (i : ι) : (v i : ℝ) * character {i} x = (v i : ℝ) + 2 * (b i : ℝ) := by
    cases h : x i <;> simp [character, sign, b, h] <;> ring
  have hvr : (∑ i, (v i : ℝ)) = 0 := by exact_mod_cast hv
  refine ⟨k + ∑ i, b i, ?_⟩
  simp only [patch, he, hk, Finset.sum_add_distrib, ← Finset.mul_sum, hvr,
    zero_add, Int.cast_add, Int.cast_sum] <;> ring

private theorem odd_energy {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ)
    (ho : ∀ x, ∃ k : ℤ, f x = 2 * (k : ℝ) + 1) :
    IsBoolean f ↔ average (fun x => f x * f x) ≤ 1 := by
  classical
  have hn : (0 : ℝ) < Fintype.card α := by positivity
  have lo (x : α) : 1 ≤ f x * f x := by
    obtain ⟨k, hk⟩ := ho x
    have hp := sq_pos_of_ne_zero (show (2*k+1 : ℤ) ≠ 0 by omega)
    have h : (1 : ℤ) ≤ (2*k+1)^2 := by omega
    rw [hk]
    simpa only [pow_two] using
      (show (1 : ℝ) ≤ (2*(k : ℝ)+1)^2 by exact_mod_cast h)
  constructor
  · intro hb
    have h (x : α) : f x * f x = 1 := by
      rcases hb x with he | he <;> rw [he] <;> norm_num
    simp [average, h, nsmul_eq_mul, hn.ne']
  · intro he
    have H := mul_le_mul_of_nonneg_left he hn.le
    unfold average at H
    rw [← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul, mul_one] at H
    have hz : (∑ x, (f x * f x - 1)) = 0 := by
      apply le_antisymm _ (Finset.sum_nonneg fun x _ => sub_nonneg.mpr (lo x))
      rw [Finset.sum_sub_distrib, sub_nonpos]
      simpa using H
    intro x
    have hx := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j (_ : j ∈ (Finset.univ : Finset α)) => sub_nonneg.mpr (lo j))).mp
      hz x (Finset.mem_univ x)
    have hp : (f x + 1) * (f x - 1) = 0 := by nlinarith only [hx]
    rcases mul_eq_zero.mp hp with h | h
    · exact Or.inl (by linarith only [h])
    · exact Or.inr (by linarith only [h])

private theorem patch_energy {ι : Type*} [Fintype ι] (g : Cube ι → ℝ) (v : ι → ℤ) :
    average (fun x => patch g v x * patch g v x) =
      average (fun x => g x * g x) +
        ∑ i, ((fourierCoeff g {i} + (v i : ℝ))^2 - (fourierCoeff g {i})^2) := by
  classical
  let b (x : Cube ι) := ∑ i, (v i : ℝ) * character {i} x
  have inner (h : Cube ι → ℝ) :
      average (fun x => b x * h x) = ∑ i, (v i : ℝ) * fourierCoeff h {i} := by
    calc
      _ = average (fun x => ∑ i, (v i : ℝ) * (h x * character {i} x)) := by
        apply congrArg average
        funext x
        dsimp only [b]
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
      _ = _ := by
        rw [cut_avg_sum Finset.univ (fun i x => (v i : ℝ) * (h x * character {i} x))]
        exact Finset.sum_congr rfl fun i _ => by
          rw [cut_avg_scale, coeffAvg (inferInstance : Fintype (Cube ι)) h {i}]
  have cb (i : ι) : fourierCoeff b {i} = (v i : ℝ) := by
    dsimp only [b]
    rw [pack_coeff_sum]
    simp [pack_coeff_scale, pack_coeff_ch, mul_ite]
  have add (h k : Cube ι → ℝ) :
      average (fun x => h x + k x) = average h + average k := by
    simp only [average, Finset.sum_add_distrib, mul_add]
  have pt (x : Cube ι) : patch g v x * patch g v x =
      g x * g x + (2 * (b x * g x) + b x * b x) := by
    change (g x + b x) * (g x + b x) = _
    ring
  simp_rw [pt]
  rw [add (fun x => g x * g x) (fun x => 2 * (b x * g x) + b x * b x),
    add (fun x => 2 * (b x * g x)) (fun x => b x * b x),
    cut_avg_scale 2 (fun x => b x * g x), inner g, inner b]
  simp_rw [cb]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply congrArg (average (fun x => g x * g x) + ·)
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem nearest (r : ℝ) (hr : |r| ≤ 1/2) (z : ℤ) :
    r^2 ≤ (r + (z : ℝ))^2 := by
  obtain ⟨hl, hu⟩ := abs_le.mp hr
  rcases lt_trichotomy z 0 with h | h | h
  · have h' : (z : ℝ) ≤ -1 := by exact_mod_cast (show z ≤ -1 by omega)
    nlinarith only [mul_nonneg (show 0 ≤ -(z : ℝ) by linarith)
      (show 0 ≤ -(z : ℝ) - 2*r by linarith)]
  · subst z
    simp
  · have h' : (1 : ℝ) ≤ z := by exact_mod_cast (show 1 ≤ z by omega)
    nlinarith only [mul_nonneg (show 0 ≤ (z : ℝ) by linarith)
      (show 0 ≤ (z : ℝ) + 2*r by linarith)]

/-- Exact completion test for a proposed nonlinear spectrum. Start with any
odd-integer-valued realization `g`. Among *all* integral singleton repairs
preserving its score, it suffices to test one repair `v` whose corrected
coefficients lie in a common interval of length one. Its Booleanity is one
scalar inequality; neither a search over other repairs nor a pointwise
Booleanity test is needed. The mean and all nonsingleton coefficients survive. -/
theorem optimal_singleton_completion {ι : Type*} [Fintype ι]
    (g : Cube ι → ℝ) (hg : ∀ x, ∃ k : ℤ, g x = 2 * (k : ℝ) + 1)
    (v : ι → ℤ) (hv : ∑ i, v i = 0) (m : ℝ)
    (hnear : ∀ i, |fourierCoeff g {i} + (v i : ℝ) - m| ≤ 1/2) :
    ((∃ w : ι → ℤ, (∑ i, w i) = 0 ∧ IsBoolean (patch g w)) ↔
      IsBoolean (patch g v)) ∧
    (IsBoolean (patch g v) ↔
      average (fun x => g x * g x) +
        ∑ i, ((fourierCoeff g {i} + (v i : ℝ))^2 - (fourierCoeff g {i})^2) ≤ 1) ∧
    singletonSum (patch g v) = singletonSum g ∧
    ∀ s : Finset ι, s.card ≠ 1 → fourierCoeff (patch g v) s = fourierCoeff g s := by
  classical
  have test (w : ι → ℤ) (hw : ∑ i, w i = 0) := odd_energy (patch g w) (odd_patch g hg w hw)
  refine ⟨⟨?_, fun hb => ⟨v, hv, hb⟩⟩, ?_, ?_, ?_⟩
  · rintro ⟨w, hw, hb⟩
    apply (test v hv).mpr
    apply le_trans _ ((test w hw).mp hb)
    rw [patch_energy, patch_energy]
    apply add_le_add_left
    have step (i : ι) :
        (fourierCoeff g {i} + (v i : ℝ))^2 - (fourierCoeff g {i})^2 ≤
          ((fourierCoeff g {i} + (w i : ℝ))^2 - (fourierCoeff g {i})^2) +
            2*m*((v i : ℝ) - (w i : ℝ)) := by
      have H := nearest _ (hnear i) (w i - v i)
      push_cast at H
      nlinarith only [H]
    have hvr : (∑ i, (v i : ℝ)) = 0 := by exact_mod_cast hv
    have hwr : (∑ i, (w i : ℝ)) = 0 := by exact_mod_cast hw
    have van : (∑ i, 2*m*((v i : ℝ) - (w i : ℝ))) = 0 := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, hvr, hwr]
      ring
    have H := Finset.sum_le_sum (s := Finset.univ) (fun i _ => step i)
    simpa only [Finset.sum_add_distrib, van, add_zero] using H
  · simpa only [patch_energy] using test v hv
  · have hvr : (∑ i, (v i : ℝ)) = 0 := by exact_mod_cast hv
    simp [singletonSum, coeff_patch, Finset.sum_add_distrib, hvr]
  · intro s hs
    have hn (i : ι) : ({i} : Finset ι) ≠ s := by
      rintro rfl
      exact hs (Finset.card_singleton i)
    simp [coeff_patch, hn]

end SingletonRepair
```
