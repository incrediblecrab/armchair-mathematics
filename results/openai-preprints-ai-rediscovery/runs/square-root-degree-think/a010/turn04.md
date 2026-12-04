```lean
namespace SpacedOddSpectrum

private def lev (j : ℕ) := 6*j + 1

private noncomputable def energy (N : ℕ) (v : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
    v i * v j / ((lev i : ℝ) + lev j + 1)

private noncomputable def radial (N : ℕ) (v : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range N, v j * t ^ lev j

/-- Removing an exponent from the moment matrix costs exactly one square. -/
private theorem peel (N k : ℕ) (v : ℕ → ℝ) :
    let w := fun i => v i * ((lev i : ℝ) - k) / ((lev i : ℝ) + k + 1)
    energy N v = energy N w + (2*(k : ℝ)+1) *
      (∑ i ∈ Finset.range N, v i / ((lev i : ℝ) + k + 1))^2 := by
  let w := fun i => v i * ((lev i : ℝ) - k) / ((lev i : ℝ) + k + 1)
  let b := fun i => v i / ((lev i : ℝ) + k + 1)
  have entry (i j : ℕ) :
      v i * v j / ((lev i : ℝ) + lev j + 1) =
        w i * w j / ((lev i : ℝ) + lev j + 1) +
        (2*(k : ℝ)+1) * (b i * b j) := by
    dsimp only [w,b]
    field_simp (disch := positivity) <;> ring
  change energy N v = energy N w + (2*(k : ℝ)+1) * (∑ i ∈ Finset.range N, b i)^2
  unfold energy
  simp_rw [entry]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, pow_two]

private theorem endpoint (m : ℕ) (v : ℕ → ℝ) :
    (v 0)^2 ≤ (6*(m : ℝ)+3) * energy (m+1) v := by
  induction m generalizing v with
  | zero =>
    simp [energy, lev] <;> ring_nf <;> norm_num
  | succ m ih =>
    let k := lev (m+1)
    let w := fun i => v i * ((lev i : ℝ) - k) / ((lev i : ℝ) + k + 1)
    have wz : w (m+1) = 0 := by simp [w,k]
    have remove : energy (m+2) w = energy (m+1) w := by
      simp [energy, Finset.sum_range_succ, wz]
    have hsplit := peel (m+2) k v
    change energy (m+2) v = energy (m+2) w + _ at hsplit
    rw [remove] at hsplit
    have order : energy (m+1) w ≤ energy (m+2) v := by
      rw [hsplit]
      exact le_add_of_nonneg_right (by positivity)
    have ha := (ih w).trans (mul_le_mul_of_nonneg_left order (by positivity))
    have ep : 0 ≤ energy (m+2) v := by
      by_contra! hn
      have hh := mul_neg_of_pos_of_neg (show 0 < 6*(m : ℝ)+3 by positivity) hn
      linarith only [sq_nonneg (w 0), ha, hh]
    have link : w 0 * (2*(m : ℝ)+3) = -(v 0) * (2*(m : ℝ)+2) := by
      dsimp [w,k,lev]
      push_cast
      field_simp (disch := positivity) <;> ring
    have hs := congrArg (fun x : ℝ => x^2) link
    have ht := mul_le_mul_of_nonneg_right ha (sq_nonneg (2*(m : ℝ)+3))
    change (v 0)^2 ≤ (6*((m+1 : ℕ) : ℝ)+3) * energy (m+2) v
    rw [Nat.cast_add, Nat.cast_one]
    apply (mul_le_mul_iff_of_pos_right
      (show 0 < (2*(m : ℝ)+2)^2 by positivity)).mp
    nlinarith only [hs, ht,
      mul_nonneg (show 0 ≤ 6*(m : ℝ)+9 by positivity) ep]

private theorem integrate_sum (s : Finset ℕ) (g : ℕ → ℝ → ℝ)
    (hg : ∀ i, Continuous (g i)) :
    (∫ t : ℝ in 0..1, ∑ i ∈ s, g i t) =
      ∑ i ∈ s, ∫ t : ℝ in 0..1, g i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hc : Continuous (fun t => ∑ j ∈ s, g j t) := by fun_prop
    rw [intervalIntegral.integral_add ((hg i).intervalIntegrable _ _)
      (hc.intervalIntegrable _ _), ih]

private theorem radial_energy (N : ℕ) (v : ℕ → ℝ) :
    (∫ t : ℝ in 0..1, (radial N v t)^2) = energy N v := by
  let g (i j : ℕ) (t : ℝ) := (v i * v j) * t ^ (lev i + lev j)
  have expand (t : ℝ) : (radial N v t)^2 =
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, g i j t := by
    simp only [radial, pow_two, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    dsimp [g]
    rw [pow_add]
    ring
  simp_rw [expand]
  rw [integrate_sum (Finset.range N) (fun i t => ∑ j ∈ Finset.range N, g i j t)
    (by intro i; dsimp [g]; fun_prop)]
  unfold energy
  apply Finset.sum_congr rfl
  intro i _
  rw [integrate_sum (Finset.range N) (g i) (by intro j; dsimp [g]; fun_prop)]
  apply Finset.sum_congr rfl
  intro j _
  dsimp only [g]
  rw [intervalIntegral.integral_const_mul, integral_pow]
  simp [div_eq_mul_inv, Nat.cast_add]

private noncomputable def bias {n : ℕ} (f : Cube (Fin n) → ℝ) (t : ℝ) : ℝ :=
  ∑ S : Finset (Fin n), fourierCoeff f S * t^S.card

private theorem bias_formula {n : ℕ} (f : Cube (Fin n) → ℝ) (t : ℝ) :
    bias f t = average (fun x => f x * ∏ i, (1 + t * sign (x i))) := by
  classical
  have hu : (Finset.univ : Finset (Fin n)).powerset = Finset.univ := by ext; simp
  have prod (x : Cube (Fin n)) :
      (∏ i, (1 + t * sign (x i))) = ∑ S : Finset (Fin n), t^S.card * character S x := by
    simpa only [hu, Finset.prod_mul_distrib, Finset.prod_const, character] using
      (Finset.prod_one_add (Finset.univ : Finset (Fin n)) (f := fun i => t * sign (x i)))
  simp_rw [prod, Finset.mul_sum]
  rw [cut_avg_sum Finset.univ (fun S x => f x * (t^S.card * character S x))]
  unfold bias
  apply Finset.sum_congr rfl
  intro S _
  rw [mul_comm, coeffAvg (inferInstance : Fintype (Cube (Fin n))), ← cut_avg_scale]
  apply congrArg average
  funext x
  ring

private theorem bias_band {n : ℕ} (f : Cube (Fin n) → ℝ) (hf : IsBoolean f)
    (t : ℝ) (hl : -1 ≤ t) (hu : t ≤ 1) : -1 ≤ bias f t ∧ bias f t ≤ 1 := by
  classical
  let W (x : Cube (Fin n)) := ∏ i, (1 + t * sign (x i))
  have wp (x : Cube (Fin n)) : 0 ≤ W x := by
    apply Finset.prod_nonneg
    intro i _
    cases h : x i <;> simp [sign] <;> linarith
  have wc : (fun _ : Cube (Fin n) => (1 : ℝ)) = character ∅ := by
    funext x; simp [character]
  have hw : average W = 1 := by
    have hh := bias_formula (fun _ : Cube (Fin n) => (1 : ℝ)) t
    change _ = average (fun x => 1 * W x) at hh
    simp only [one_mul] at hh
    rw [← hh]
    simp [bias, wc, pack_coeff_ch, ite_mul]
  have mono (p q : Cube (Fin n) → ℝ) (h : ∀ x, p x ≤ q x) : average p ≤ average q :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun x _ => h x)) (by positivity)
  have low := mono (fun x => -W x) (fun x => f x * W x) (by
    intro x; rcases hf x with h | h <;> rw [h] <;> linarith [wp x])
  have up := mono (fun x => f x * W x) W (by
    intro x; rcases hf x with h | h <;> rw [h] <;> linarith [wp x])
  have hn : average (fun x => -W x) = -average W := by
    simp [average, Finset.sum_neg_distrib]
  rw [hn, hw] at low
  rw [hw] at up
  rw [bias_formula]
  exact ⟨low,up⟩

/-- There may be arbitrarily many nonlinear levels and arbitrarily many even
levels. Only the occupied odd levels must belong to `1,7,13,...,6m+1`. -/
theorem six_spaced_bound {n : ℕ} (f : Cube (Fin n) → ℝ) (hf : IsBoolean f)
    (m : ℕ) (support : ∀ S : Finset (Fin n), Odd S.card → fourierCoeff f S ≠ 0 →
      ∃ j ≤ m, S.card = 6*j+1) :
    (singletonSum f)^2 ≤ 6*(m : ℝ)+3 := by
  classical
  let v (j : ℕ) := ∑ S : Finset (Fin n),
    if S.card = lev j then fourierCoeff f S else 0
  have v0 : v 0 = singletonSum f := by
    have pt (S : Finset (Fin n)) :
        (if S.card = lev 0 then fourierCoeff f S else 0) =
          ∑ i : Fin n, if ({i} : Finset (Fin n)) = S then fourierCoeff f {i} else 0 := by
      by_cases h : S.card = 1
      · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp h
        simp [lev]
      · have hn (i : Fin n) : ({i} : Finset (Fin n)) ≠ S := by
          rintro rfl; simp at h
        simp [lev,h,hn]
    simp only [v,pt]
    rw [Finset.sum_comm]
    simp [singletonSum]
  have diag (t : ℝ) : radial (m+1) v t = (bias f t - bias f (-t))/2 := by
    unfold radial
    simp only [v, Finset.sum_mul]
    rw [Finset.sum_comm]
    unfold bias
    rw [← Finset.sum_sub_distrib, div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro S _
    rcases Nat.even_or_odd S.card with he | ho
    · have hn (j : ℕ) : S.card ≠ lev j := by
        obtain ⟨a, ha⟩ := he
        dsimp [lev]
        omega
      simp [hn, he.neg_pow]
    · by_cases hz : fourierCoeff f S = 0
      · simp [hz]
      · obtain ⟨j,hj,hcard⟩ := support S ho hz
        change S.card = lev j at hcard
        rw [Finset.sum_eq_single j]
        · rw [if_pos hcard, ho.neg_pow, hcard]
          ring
        · intro b _ hb
          have hn : S.card ≠ lev b := by unfold lev at *; omega
          simp [hn]
        · intro hn
          exact (hn (Finset.mem_range.mpr (by omega))).elim
  have ep : energy (m+1) v ≤ 1 := by
    rw [← radial_energy]
    calc
      _ ≤ ∫ _t : ℝ in 0..1, (1 : ℝ) := by
        apply intervalIntegral.integral_mono_on (by norm_num)
        · exact (show Continuous (fun t => (radial (m+1) v t)^2) by
            unfold radial; fun_prop).intervalIntegrable _ _
        · exact continuous_const.intervalIntegrable _ _
        · intro t ht
          have h := bias_band f hf t (by linarith [ht.1]) ht.2
          have hn := bias_band f hf (-t) (by linarith [ht.2]) (by linarith [ht.1])
          rw [diag]
          have a : 0 ≤ 2 - (bias f t - bias f (-t)) := by linarith [h.2, hn.1]
          have b : 0 ≤ 2 + (bias f t - bias f (-t)) := by linarith [h.1, hn.2]
          nlinarith only [mul_nonneg a b]
      _ = 1 := by simp
  rw [← v0]
  exact (endpoint m v).trans (by simpa using
    mul_le_mul_of_nonneg_left ep (show 0 ≤ 6*(m : ℝ)+3 by positivity))

theorem residue_one_bound {n : ℕ} (f : Cube (Fin n) → ℝ) (hf : IsBoolean f)
    (support : ∀ S : Finset (Fin n), Odd S.card → fourierCoeff f S ≠ 0 →
      S.card % 6 = 1) :
    (singletonSum f)^2 ≤ (fourierDegree f : ℝ) + 3 := by
  classical
  have h := six_spaced_bound f hf (fourierDegree f / 6) (by
    intro S ho hn
    have hd : S.card ≤ fourierDegree f :=
      Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)
    have hr := support S ho hn
    exact ⟨S.card / 6, by omega, by omega⟩)
  have hi : 6 * (fourierDegree f / 6) ≤ fourierDegree f := by omega
  have hh : 6 * ((fourierDegree f / 6 : ℕ) : ℝ) ≤ (fourierDegree f : ℝ) := by
    exact_mod_cast hi
  linarith

end SpacedOddSpectrum
```
