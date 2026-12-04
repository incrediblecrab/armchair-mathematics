```lean
namespace SignedShellMuntz

open MeasureTheory intervalIntegral

noncomputable def layer {n : ℕ} (f : Cube (Fin n) → ℝ) (j : ℕ) : ℝ :=
  ∑ s : Finset (Fin n), if s.card = j then fourierCoeff f s else 0

private theorem layer_one {n : ℕ} (f : Cube (Fin n) → ℝ) :
    layer f 1 = singletonSum f := by
  classical
  have h (s : Finset (Fin n)) :
      (if s.card = 1 then fourierCoeff f s else 0) =
        ∑ i : Fin n, if s = {i} then fourierCoeff f {i} else 0 := by
    by_cases hs : s.card = 1
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hs
      simp
    · have hn (i : Fin n) : s ≠ {i} := by
        rintro rfl
        exact hs (Finset.card_singleton i)
      simp [hs, hn]
  unfold layer singletonSum
  simp_rw [h]
  rw [Finset.sum_comm]
  simp

private theorem avg_mono' {α : Type*} [Fintype α] {g h : α → ℝ}
    (hle : ∀ x, g x ≤ h x) : average g ≤ average h := by
  unfold average
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hle x) (by positivity)

private theorem full_bound {n : ℕ} (f : Cube (Fin n) → ℝ) (hf : IsBoolean f)
    (V : Finset ℕ) (hV : ∀ s : Finset (Fin n), s.card ∈ V)
    (t : ℝ) (ht : |t| ≤ 1) : |∑ j ∈ V, layer f j * t^j| ≤ 1 := by
  classical
  let w (x : Cube (Fin n)) := ∏ i, (1 + t * sign (x i))
  have hw (x : Cube (Fin n)) : 0 ≤ w x := by
    apply Finset.prod_nonneg
    intro i _
    obtain ⟨hl, hu⟩ := abs_le.mp ht
    cases e : x i <;> simp [sign, e] <;> linarith
  have expand (x : Cube (Fin n)) :
      w x = ∑ s : Finset (Fin n), t^s.card * character s x := by
    dsimp only [w]
    rw [Finset.prod_one_add]
    simp [Finset.prod_mul_distrib, character]
  have diag (g : Cube (Fin n) → ℝ) :
      average (fun x => g x * w x) =
        ∑ s : Finset (Fin n), t^s.card * fourierCoeff g s := by
    calc
      _ = average (fun x => ∑ s : Finset (Fin n), t^s.card * (g x * character s x)) := by
        apply congrArg average
        funext x
        rw [expand, Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ => by ring
      _ = _ := by
        rw [cut_avg_sum Finset.univ
          (fun (s : Finset (Fin n)) (x : Cube (Fin n)) => t^s.card * (g x * character s x))]
        apply Finset.sum_congr rfl
        intro s _
        rw [cut_avg_scale, coeffAvg (inferInstance : Fintype (Cube (Fin n)))]
  have hc (s : Finset (Fin n)) :
      fourierCoeff (fun _ : Cube (Fin n) => (1 : ℝ)) s = if s = ∅ then 1 else 0 := by
    rw [coeffAvg (inferInstance : Fintype (Cube (Fin n)))]
    simpa [character] using cut_orth s (∅ : Finset (Fin n))
  have hm : average w = 1 := by
    simpa [hc, mul_ite] using diag (fun _ => 1)
  have hneg : average (fun x => -w x) = -average w := by
    simp [average, Finset.sum_neg_distrib]
  have hb (x : Cube (Fin n)) : -w x ≤ f x * w x ∧ f x * w x ≤ w x := by
    rcases hf x with h | h <;> rw [h] <;> constructor <;> nlinarith only [hw x]
  have h₁ := avg_mono' (fun x => (hb x).1)
  have h₂ := avg_mono' (fun x => (hb x).2)
  rw [hneg, hm] at h₁
  rw [hm] at h₂
  have group : (∑ j ∈ V, layer f j * t^j) =
      ∑ s : Finset (Fin n), t^s.card * fourierCoeff f s := by
    simp only [layer, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    simp [hV s, mul_comm]
  rw [group, ← diag]
  exact abs_le.mpr ⟨h₁, h₂⟩

noncomputable def freq (m i : ℕ) : ℝ := (m : ℝ) * i + 1/2

private theorem freq_pos (m i : ℕ) : 0 < freq m i := by
  unfold freq
  positivity

noncomputable def damp (m k i : ℕ) : ℝ :=
  (freq m k - freq m i) / (freq m k + freq m i)

private noncomputable def gram (m : ℕ) (U : Finset ℕ) (c : ℕ → ℝ) : ℝ :=
  ∑ i ∈ U, ∑ j ∈ U, c i * c j / (freq m i + freq m j)

private theorem gram_split (m k : ℕ) (U : Finset ℕ) (c : ℕ → ℝ) :
    gram m U c - gram m U (fun i => c i * damp m k i) =
      (2 * freq m k) * (∑ i ∈ U, c i / (freq m k + freq m i))^2 := by
  let u i := c i / (freq m k + freq m i)
  have hn (i j : ℕ) : freq m i + freq m j ≠ 0 :=
    (add_pos (freq_pos m i) (freq_pos m j)).ne'
  have entry (i j : ℕ) :
      c i * c j / (freq m i + freq m j) -
        (c i * damp m k i) * (c j * damp m k j) / (freq m i + freq m j) =
        (2 * freq m k) * (u i * u j) := by
    dsimp only [u, damp]
    field_simp [hn k i, hn k j, hn i j] <;> ring
  change _ = (2 * freq m k) * (∑ i ∈ U, u i)^2
  unfold gram
  simp only [← Finset.sum_sub_distrib, entry, ← Finset.mul_sum, ← Finset.sum_mul, pow_two]

private theorem drop_one (m k : ℕ) (U : Finset ℕ) (c : ℕ → ℝ) :
    gram m U (fun i => c i * damp m k i) ≤ gram m U c := by
  apply sub_nonneg.mp
  rw [gram_split]
  exact mul_nonneg (mul_nonneg (by norm_num) (freq_pos m k).le) (sq_nonneg _)

private theorem drop_many (m : ℕ) (U D : Finset ℕ) (c : ℕ → ℝ) :
    gram m U (fun i => c i * ∏ k ∈ D, damp m k i) ≤ gram m U c := by
  classical
  induction D using Finset.induction_on with
  | empty => simp
  | @insert k D hk ih =>
    have h (i : ℕ) : (c i * ∏ j ∈ insert k D, damp m j i) =
        (c i * ∏ j ∈ D, damp m j i) * damp m k i := by
      rw [Finset.prod_insert hk]
      ring
    simp_rw [h]
    exact (drop_one m k U (fun i => c i * ∏ j ∈ D, damp m j i)).trans ih

private theorem int_sum {ι : Type*} (U : Finset ι) (g : ι → ℝ → ℝ)
    (hg : ∀ i, Continuous (g i)) :
    (∫ x : ℝ in 0..1, ∑ i ∈ U, g i x) = ∑ i ∈ U, ∫ x : ℝ in 0..1, g i x := by
  classical
  have cont (s : Finset ι) : Continuous (fun x => ∑ i ∈ s, g i x) := by
    first
    | exact continuous_finsetSum s (fun i _ => hg i)
    | exact continuous_finset_sum s (fun i _ => hg i)
    | induction s using Finset.induction_on with
      | empty => simpa only [Finset.sum_empty] using
          (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))
      | @insert i s hi ih =>
        have ha := (hg i).add ih
        change Continuous (fun x : ℝ => g i x + ∑ j ∈ s, g j x) at ha
        simpa only [Finset.sum_insert hi] using ha
  induction U using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add ((hg i).intervalIntegrable _ _)
      ((cont s).intervalIntegrable _ _), ih]

private theorem gram_integral (m : ℕ) (U : Finset ℕ) (c : ℕ → ℝ) :
    (∫ x : ℝ in 0..1, (∑ i ∈ U, c i * x^(m*i))^2) = gram m U c := by
  have entry (i j : ℕ) :
      (∫ x : ℝ in 0..1, (c i * c j) * x^(m*i+m*j)) =
        c i * c j / (freq m i + freq m j) := by
    have e : freq m i + freq m j = ((m*i+m*j : ℕ) : ℝ) + 1 := by
      simp [freq] <;> ring
    rw [e, intervalIntegral.integral_const_mul, integral_pow]
    simp [div_eq_mul_inv]
  have expand (x : ℝ) :
      (∑ i ∈ U, c i * x^(m*i))^2 =
        ∑ i ∈ U, ∑ j ∈ U, (c i * c j) * x^(m*i+m*j) := by
    simp only [pow_two, Finset.sum_mul, Finset.mul_sum, pow_add]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [expand]
  rw [int_sum U (fun i x => ∑ j ∈ U, (c i * c j) * x^(m*i+m*j)) (by intro i; fun_prop)]
  apply Finset.sum_congr rfl
  intro i _
  rw [int_sum U (fun j x => (c i * c j) * x^(m*i+m*j)) (by intro j; fun_prop)]
  exact Finset.sum_congr rfl fun j _ => entry i j

private theorem gram_nonneg (m : ℕ) (U : Finset ℕ) (c : ℕ → ℝ) :
    0 ≤ gram m U c := by
  rw [← gram_integral]
  apply intervalIntegral.integral_nonneg (by norm_num)
  intros
  exact sq_nonneg _

private theorem gram_le_one (m : ℕ) (U : Finset ℕ) (c : ℕ → ℝ)
    (hb : ∀ x ∈ Set.Icc (0 : ℝ) 1, |∑ i ∈ U, c i * x^(m*i)| ≤ 1) :
    gram m U c ≤ 1 := by
  have hle : (∫ x : ℝ in 0..1, (∑ i ∈ U, c i * x^(m*i))^2) ≤
      ∫ _x : ℝ in 0..1, (1 : ℝ) := by
    apply intervalIntegral.integral_mono_on (by norm_num)
    · apply Continuous.intervalIntegrable
      fun_prop
    · exact continuous_const.intervalIntegrable _ _
    · intro x hx
      simpa only [← sq, sq_abs, one_pow] using
        mul_self_le_mul_self (abs_nonneg _) (hb x hx)
  simpa [gram_integral] using hle

noncomputable def oddLayer {n : ℕ} (f : Cube (Fin n) → ℝ) (j : ℕ) : ℝ := by
  classical
  exact if Odd j then layer f j else 0

private theorem odd_gram {n : ℕ} (f : Cube (Fin n) → ℝ) (hf : IsBoolean f)
    (U : Finset ℕ) (hU : ∀ j : ℕ, Odd j → j ∉ U → layer f j = 0) (m : ℕ) :
    gram m U (oddLayer f) ≤ 1 := by
  classical
  let V := Finset.range (n+1) ∪ U
  have hV (s : Finset (Fin n)) : s.card ∈ V := by
    have hs : s.card ≤ n := by simpa using s.card_le_univ
    exact Finset.mem_union_left _ (Finset.mem_range.mpr (by omega))
  have truncate (t : ℝ) : (∑ j ∈ U, oddLayer f j * t^j) =
      ∑ j ∈ V, oddLayer f j * t^j := by
    apply Finset.sum_subset (Finset.subset_union_right (s₁ := Finset.range (n+1)) (s₂ := U))
    intro j _ hj
    by_cases ho : Odd j
    · simp [oddLayer, ho, hU j ho hj]
    · simp [oddLayer, ho]
  have hb (t : ℝ) (ht : |t| ≤ 1) : |∑ j ∈ U, oddLayer f j * t^j| ≤ 1 := by
    have term (j : ℕ) : oddLayer f j * t^j =
        (layer f j * t^j - layer f j * (-t)^j)/2 := by
      rcases Nat.even_or_odd j with he | ho
      · have hn : ¬ Odd j := by
          obtain ⟨a, ha⟩ := he
          rintro ⟨b, hb'⟩
          omega
        rw [show oddLayer f j = 0 by simp [oddLayer, hn], he.neg_pow]
        ring
      · rw [show oddLayer f j = layer f j by simp [oddLayer, ho], ho.neg_pow]
        ring
    rw [truncate]
    simp_rw [term]
    simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib]
    have hp := abs_le.mp (full_bound f hf V hV t ht)
    have hn := abs_le.mp (full_bound f hf V hV (-t) (by simpa using ht))
    exact abs_le.mpr ⟨by linarith [hp.1, hn.2], by linarith [hp.2, hn.1]⟩
  apply gram_le_one
  intro x hx
  have hp : |x^m| ≤ 1 := by
    rw [abs_of_nonneg (pow_nonneg hx.1 _)]
    exact pow_le_one₀ hx.1 hx.2
  simpa only [pow_mul] using hb (x^m) hp

noncomputable def filtered {n : ℕ} (f : Cube (Fin n) → ℝ)
    (m : ℕ) (D : Finset ℕ) (j : ℕ) : ℝ :=
  oddLayer f j * ∏ k ∈ D, damp m k j

theorem damped_moment {n : ℕ} (f : Cube (Fin n) → ℝ) (hf : IsBoolean f)
    (U D : Finset ℕ) (hU : ∀ j : ℕ, Odd j → j ∉ U → layer f j = 0) (m k : ℕ) :
    (2 * freq m k) * (∑ j ∈ U, filtered f m D j / (freq m k + freq m j))^2 ≤ 1 := by
  let b := filtered f m D
  have hu : gram m U b ≤ 1 :=
    (drop_many m U D (oddLayer f)).trans (odd_gram f hf U hU m)
  have he := gram_split m k U b
  have hn := gram_nonneg m U (fun j => b j * damp m k j)
  change (2 * freq m k) * (∑ j ∈ U, b j / (freq m k + freq m j))^2 ≤ 1
  linarith only [hu, he, hn]

/-- Levels not removed by `D` contribute a signed residual, not an absolute error. -/
theorem signed_shell_residual {n : ℕ} (f : Cube (Fin n) → ℝ) (hf : IsBoolean f)
    (U D : Finset ℕ) (h1 : 1 ∈ U) (hU : ∀ j : ℕ, Odd j → j ∉ U → layer f j = 0)
    (m : ℕ) :
    (singletonSum f * ∏ j ∈ D, damp m j 1 +
      ∑ j ∈ U.erase 1, (2 * freq m 1) *
        (filtered f m D j / (freq m 1 + freq m j)))^2 ≤ 2 * (m : ℝ) + 1 := by
  let a := 2 * freq m 1
  let u (j : ℕ) := filtered f m D j / (freq m 1 + freq m j)
  have ha : 0 < a := mul_pos (by norm_num) (freq_pos m 1)
  have hu1 : a * u 1 = singletonSum f * ∏ j ∈ D, damp m j 1 := by
    dsimp only [u]
    rw [show freq m 1 + freq m 1 = a by dsimp only [a]; ring]
    calc
      a * (filtered f m D 1 / a) = filtered f m D 1 := by field_simp [ha.ne']
      _ = _ := by simp [filtered, oddLayer, layer_one]
  have hs : singletonSum f * ∏ j ∈ D, damp m j 1 + ∑ j ∈ U.erase 1, a * u j =
      a * ∑ j ∈ U, u j := by
    calc
      _ = a * (∑ j ∈ U.erase 1, u j) + a * u 1 := by rw [Finset.mul_sum, hu1, add_comm]
      _ = _ := by rw [← mul_add, Finset.sum_erase_add _ _ h1]
  have hv : a * (∑ j ∈ U, u j)^2 ≤ 1 := damped_moment f hf U D hU m 1
  calc
    _ = (a * ∑ j ∈ U, u j)^2 := congrArg (fun z : ℝ => z^2) hs
    _ ≤ a := by nlinarith only [mul_le_mul_of_nonneg_left hv ha.le]
    _ = _ := by simp [a, freq] <;> ring

private theorem factor_one (m j : ℕ) : damp m j 1 =
    ((m : ℝ) * ((j : ℝ) - 1)) / ((m : ℝ) * ((j : ℝ) + 1) + 1) := by
  unfold damp freq
  norm_num only [Nat.cast_one, mul_one]
  congr 1 <;> ring

theorem signed_shell_product {n : ℕ} (f : Cube (Fin n) → ℝ) (hf : IsBoolean f)
    (D : Finset ℕ) (h1 : 1 ∉ D)
    (hD : ∀ j : ℕ, Odd j → j ≠ 1 → j ∉ D → layer f j = 0) (m : ℕ) :
    (singletonSum f *
      ∏ j ∈ D, ((m : ℝ) * ((j : ℝ) - 1)) / ((m : ℝ) * ((j : ℝ) + 1) + 1))^2
      ≤ 2 * (m : ℝ) + 1 := by
  classical
  let U := insert 1 D
  have hi : 1 ∈ U := Finset.mem_insert_self _ _
  have hu (j : ℕ) (ho : Odd j) (hj : j ∉ U) : layer f j = 0 := by
    exact hD j ho (fun he => hj (he ▸ hi)) (fun he => hj (Finset.mem_insert_of_mem he))
  have hv := signed_shell_residual f hf U D hi hu m
  have hz (j : ℕ) (hj : j ∈ U.erase 1) : filtered f m D j = 0 := by
    obtain ⟨hne, hjU⟩ := Finset.mem_erase.mp hj
    have hjD : j ∈ D := (Finset.mem_insert.mp hjU).resolve_left hne
    have hp : (∏ k ∈ D, damp m k j) = 0 := Finset.prod_eq_zero hjD (by simp [damp])
    simp [filtered, hp]
  have hs : (∑ j ∈ U.erase 1, (2 * freq m 1) *
      (filtered f m D j / (freq m 1 + freq m j))) = 0 :=
    Finset.sum_eq_zero fun j hj => by simp [hz j hj]
  rw [hs, add_zero] at hv
  simpa only [factor_one] using hv

/-- It suffices to filter sign changes: nonzero levels of the favorable sign can remain. -/
theorem signed_shell_one_sided {n : ℕ} (f : Cube (Fin n) → ℝ) (hf : IsBoolean f)
    (U D : Finset ℕ) (h1 : 1 ∈ U) (hU : ∀ j : ℕ, Odd j → j ∉ U → layer f j = 0)
    (m : ℕ) (hsgn : ∀ j ∈ U.erase 1, 0 ≤ filtered f m D j) :
    singletonSum f *
        ∏ j ∈ D, ((m : ℝ) * ((j : ℝ) - 1)) / ((m : ℝ) * ((j : ℝ) + 1) + 1)
      ≤ Real.sqrt (2 * (m : ℝ) + 1) := by
  let A := singletonSum f * ∏ j ∈ D, damp m j 1
  let R := ∑ j ∈ U.erase 1, (2 * freq m 1) *
      (filtered f m D j / (freq m 1 + freq m j))
  have hr : 0 ≤ R := Finset.sum_nonneg fun j hj =>
    mul_nonneg (mul_nonneg (by norm_num) (freq_pos m 1).le)
      (div_nonneg (hsgn j hj) (add_pos (freq_pos m 1) (freq_pos m j)).le)
  have hb : (A+R)^2 ≤ 2 * (m : ℝ) + 1 := signed_shell_residual f hf U D h1 hU m
  have h : A ≤ Real.sqrt (2 * (m : ℝ) + 1) := calc
    A ≤ A+R := le_add_of_nonneg_right hr
    _ ≤ |A+R| := le_abs_self _
    _ = Real.sqrt ((A+R)^2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ _ := Real.sqrt_le_sqrt hb
  simpa only [A, factor_one] using h

end SignedShellMuntz
```
