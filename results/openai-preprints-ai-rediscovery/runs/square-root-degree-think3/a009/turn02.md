```lean
namespace SpectralSynthesis

def upper {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : Finset ι → ℤ) (t : Finset ι) : ℤ :=
  ∑ s : Finset ι, if t ⊆ s then a s else 0

private def value {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : Finset ι → ℤ) (x : Cube ι) : ℤ :=
  ∑ s : Finset ι, a s * ∏ i ∈ s, (1 + (-2 : ℤ) * (x i).toNat)

private theorem odd_value {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (a : Finset ι → ℤ)
    (hface : ∀ t : Finset ι, t.card ≤ k →
      (2 : ℤ)^(k+1) ∣ (-2 : ℤ)^t.card * upper a t -
        (if t = ∅ then (2 : ℤ)^k else 0))
    (x : Cube ι) :
    ∃ m : ℤ, value a x = (2 : ℤ)^k * (1 + 2*m) := by
  classical
  have hd (t : Finset ι) : (2 : ℤ)^(k+1) ∣
      (-2 : ℤ)^t.card * upper a t - (if t = ∅ then (2 : ℤ)^k else 0) := by
    by_cases h : t.card ≤ k
    · exact hface t h
    · have ht : t ≠ ∅ := by rintro rfl; simp at h
      rw [if_neg ht, sub_zero]
      have hpow : (2 : ℤ)^(k+1) ∣ (2 : ℤ)^t.card :=
        pow_dvd_pow _ (by omega)
      apply dvd_mul_of_dvd_left
      rw [show (-2 : ℤ) = 2 * (-1) by norm_num, mul_pow]
      exact dvd_mul_of_dvd_left hpow _
  choose b hb using hd
  have hrow (t : Finset ι) : (-2 : ℤ)^t.card * upper a t =
      (if t = ∅ then (2 : ℤ)^k else 0) + (2 : ℤ)^(k+1) * b t := by
    linarith only [hb t]
  let z (t : Finset ι) : ℤ := ∏ i ∈ t, ((x i).toNat : ℤ)
  have expand (s : Finset ι) :
      (∏ i ∈ s, (1 + (-2 : ℤ) * (x i).toNat)) =
        ∑ t : Finset ι, if t ⊆ s then (-2 : ℤ)^t.card * z t else 0 := by
    have hf : (Finset.univ.filter (fun t : Finset ι => t ⊆ s)) = s.powerset := by
      ext t
      simp
    rw [Finset.prod_one_add, ← Finset.sum_filter, hf]
    apply Finset.sum_congr rfl
    intro t _
    change (∏ i ∈ t, (-2 : ℤ) * ((x i).toNat : ℤ)) =
      (-2 : ℤ)^t.card * ∏ i ∈ t, ((x i).toNat : ℤ)
    rw [Finset.prod_mul_distrib, Finset.prod_const]
  refine ⟨∑ t, b t * z t, ?_⟩
  calc
    value a x = ∑ s : Finset ι, ∑ t : Finset ι,
        (if t ⊆ s then a s else 0) * ((-2 : ℤ)^t.card * z t) := by
      unfold value
      apply Finset.sum_congr rfl
      intro s _
      rw [expand, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      by_cases h : t ⊆ s <;> simp [h]
    _ = ∑ t : Finset ι, ∑ s : Finset ι,
        (if t ⊆ s then a s else 0) * ((-2 : ℤ)^t.card * z t) := Finset.sum_comm
    _ = ∑ t : Finset ι, ((-2 : ℤ)^t.card * upper a t) * z t := by
      apply Finset.sum_congr rfl
      intro t _
      rw [← Finset.sum_mul]
      unfold upper
      ring
    _ = _ := by
      simp only [hrow, add_mul, ite_mul, zero_mul, mul_assoc,
        Finset.sum_add_distrib, ← Finset.mul_sum]
      simp [z, pow_succ] <;> ring

/-- At `k = 6`, a spectrum of squared norm at most `4096` satisfying
the face congruences and having singleton sum at least `170` gives a
Boolean gate with singleton sum strictly exceeding the square root of its degree. -/
theorem lattice_seed_synthesis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (a : Finset ι → ℤ)
    (hdeg : ∀ s : Finset ι, k+1 < s.card → a s = 0)
    (hface : ∀ t : Finset ι, t.card ≤ k →
      (2 : ℤ)^(k+1) ∣ (-2 : ℤ)^t.card * upper a t -
        (if t = ∅ then (2 : ℤ)^k else 0))
    (hradius : (∑ s : Finset ι, (a s)^2) ≤ ((2 : ℤ)^k)^2) :
    ∃ f : Cube ι → ℝ, IsBoolean f ∧ fourierDegree f ≤ k+1 ∧
      singletonSum f = (∑ i, (a {i} : ℝ)) / (2 : ℝ)^k ∧
      ∀ s, fourierCoeff f s = (a s : ℝ) / (2 : ℝ)^k := by
  classical
  let c (s : Finset ι) : ℝ := (a s : ℝ) / (2 : ℝ)^k
  let f (x : Cube ι) : ℝ := ∑ s, c s * character s x
  have hc (s : Finset ι) : fourierCoeff f s = c s := by
    change fourierCoeff (fun x => ∑ t, c t * character t x) s = c s
    rw [pack_coeff_sum]
    simp [pack_coeff_scale, pack_coeff_ch, mul_ite]
  have hv (x : Cube ι) : (value a x : ℝ) = ∑ s, (a s : ℝ) * character s x := by
    rw [value, Int.cast_sum]
    apply Finset.sum_congr rfl
    intro s _
    rw [Int.cast_mul, Int.cast_prod]
    apply congrArg ((a s : ℝ) * ·)
    unfold character
    apply Finset.prod_congr rfl
    intro i _
    cases h : x i <;> norm_num [sign]
  have hodd (x : Cube ι) : ∃ m : ℤ, f x = 1 + 2*(m : ℝ) := by
    obtain ⟨m, hm⟩ := odd_value k a hface x
    have hm' : (value a x : ℝ) = (2 : ℝ)^k * (1 + 2*(m : ℝ)) := by
      exact_mod_cast hm
    refine ⟨m, mul_right_cancel₀ (by positivity : (2 : ℝ)^k ≠ 0) ?_⟩
    calc
      f x * (2 : ℝ)^k = ∑ s, (a s : ℝ) * character s x := by
        dsimp only [f, c]
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro s _
        field_simp <;> ring
      _ = (value a x : ℝ) := (hv x).symm
      _ = _ := hm'.trans (mul_comm _ _)
  have hlow (x : Cube ι) : 1 ≤ f x * f x := by
    obtain ⟨m, hm⟩ := hodd x
    have hn : (1 + 2*m : ℤ) ≠ 0 := by omega
    have hp := sq_pos_of_ne_zero hn
    have hi : (1 : ℤ) ≤ (1 + 2*m)^2 := by omega
    rw [hm, ← pow_two]
    exact_mod_cast hi
  have hpoint (x : Cube ι) : f x * f x =
      ∑ s, c s * (f x * character s x) := by
    calc
      _ = (∑ s, c s * character s x) * f x := rfl
      _ = _ := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun s _ => by ring
  have hE : average (fun x => f x * f x) = ∑ s, (c s)^2 := by
    simp_rw [hpoint]
    rw [cut_avg_sum Finset.univ (fun s x => c s * (f x * character s x))]
    apply Finset.sum_congr rfl
    intro s _
    calc
      _ = c s * fourierCoeff f s := by
        rw [coeffAvg (inferInstance : Fintype (Cube ι)) f s]
        exact cut_avg_scale _ _
      _ = _ := by rw [hc, pow_two]
  have hcap : (∑ s, (c s)^2) ≤ 1 := by
    have hr : (∑ s, (a s : ℝ)^2) ≤ ((2 : ℝ)^k)^2 := by exact_mod_cast hradius
    simp only [c, div_pow, ← Finset.sum_div]
    apply (div_le_iff₀ (by positivity)).2
    simpa only [one_mul] using hr
  have hp : 0 < (Fintype.card (Cube ι) : ℝ) := by positivity
  have hav := hE.le.trans hcap
  unfold average at hav
  have htotal := mul_le_mul_of_nonneg_left hav hp.le
  rw [← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul, mul_one] at htotal
  have hgap : (∑ x : Cube ι, (f x * f x - 1)) ≤ 0 := by
    rw [Finset.sum_sub_distrib, sub_nonpos]
    simpa using htotal
  refine ⟨f, ?_, ?_, ?_, hc⟩
  · intro x
    have hx := (Finset.single_le_sum (f := fun y : Cube ι => f y * f y - 1)
      (fun y _ => sub_nonneg.mpr (hlow y)) (Finset.mem_univ x)).trans hgap
    have hz : (f x + 1) * (f x - 1) = 0 := by nlinarith only [hx, hlow x]
    rcases mul_eq_zero.mp hz with h | h
    · left; linarith only [h]
    · right; linarith only [h]
  · apply Finset.sup_le
    intro s hs
    by_contra! h
    exact (Finset.mem_filter.mp hs).2 (by rw [hc]; simp [c, hdeg s h])
  · simp only [singletonSum, hc, c, Finset.sum_div]

end SpectralSynthesis
```
