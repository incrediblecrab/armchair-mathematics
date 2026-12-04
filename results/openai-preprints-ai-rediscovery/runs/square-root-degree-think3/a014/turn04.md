```lean
namespace SparseShellSigns

open MeasureTheory intervalIntegral

noncomputable def shell {n : ℕ} (f : Cube (Fin n) → ℝ) (j : ℕ) : ℝ :=
  ∑ s : Finset (Fin n), if s.card = j then fourierCoeff f s else 0

private theorem shell_one {n : ℕ} (f : Cube (Fin n) → ℝ) :
    shell f 1 = singletonSum f := by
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
  unfold shell singletonSum
  simp_rw [h]
  rw [Finset.sum_comm]
  simp

private theorem shell_above {n : ℕ} (f : Cube (Fin n) → ℝ) {j : ℕ}
    (hj : fourierDegree f < j) : shell f j = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro s _
  by_cases he : s.card = j
  · have hz : fourierCoeff f s = 0 := by
      by_contra hn
      have hh : s.card ≤ fourierDegree f :=
        Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
      omega
    simp [he, hz]
  · simp [he]

private theorem avg_mono' {α : Type*} [Fintype α] {g h : α → ℝ}
    (hle : ∀ x, g x ≤ h x) : average g ≤ average h := by
  unfold average
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hle x) (by positivity)

private theorem full_bound {n : ℕ} (f : Cube (Fin n) → ℝ) (hf : IsBoolean f)
    (V : Finset ℕ) (hV : ∀ s : Finset (Fin n), s.card ∈ V)
    (t : ℝ) (ht : |t| ≤ 1) : |∑ j ∈ V, shell f j * t^j| ≤ 1 := by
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
  have hm : average w = 1 := by simpa [hc, mul_ite] using diag (fun _ => 1)
  have hneg : average (fun x => -w x) = -average w := by
    simp [average, Finset.sum_neg_distrib]
  have hb (x : Cube (Fin n)) : -w x ≤ f x * w x ∧ f x * w x ≤ w x := by
    rcases hf x with h | h <;> rw [h] <;> constructor <;> nlinarith only [hw x]
  have h₁ := avg_mono' (fun x => (hb x).1)
  have h₂ := avg_mono' (fun x => (hb x).2)
  rw [hneg, hm] at h₁
  rw [hm] at h₂
  have group : (∑ j ∈ V, shell f j * t^j) =
      ∑ s : Finset (Fin n), t^s.card * fourierCoeff f s := by
    simp only [shell, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    simp [hV s, mul_comm]
  rw [group, ← diag]
  exact abs_le.mpr ⟨h₁, h₂⟩

private noncomputable def factor (k j : ℕ) : ℝ :=
  ((k : ℝ) - j) / ((k : ℝ) + j + 1)

private noncomputable def G (U : Finset ℕ) (c : ℕ → ℝ) : ℝ :=
  ∑ i ∈ U, ∑ j ∈ U, c i * c j / ((i : ℝ) + j + 1)

private theorem contract (U : Finset ℕ) (c : ℕ → ℝ) (k : ℕ) :
    G U (fun j => c j * factor k j) ≤ G U c := by
  let u (j : ℕ) := c j / ((k : ℝ) + j + 1)
  have pos (i j : ℕ) : (0 : ℝ) < i + j + 1 := by positivity
  have entry (i j : ℕ) :
      c i * c j / ((i : ℝ) + j + 1) -
      (c i * factor k i) * (c j * factor k j) / ((i : ℝ) + j + 1) =
        (2*(k : ℝ)+1) * (u i * u j) := by
    dsimp only [u, factor]
    field_simp [(pos i j).ne', (pos k i).ne', (pos k j).ne'] <;> ring
  have e : G U c - G U (fun j => c j * factor k j) =
      (2*(k : ℝ)+1) * (∑ j ∈ U, u j)^2 := by
    unfold G
    simp only [← Finset.sum_sub_distrib, entry, ← Finset.mul_sum, ← Finset.sum_mul, pow_two]
  apply sub_nonneg.mp
  rw [e]
  positivity

private theorem contract_seq (U : Finset ℕ) (c : ℕ → ℝ) (k : ℕ → ℕ) (r : ℕ) :
    G U (fun j => c j * ∏ i ∈ Finset.range r, factor (k i) j) ≤ G U c := by
  induction r with
  | zero => simp
  | succ r ih =>
    simp only [Finset.prod_range_succ, ← mul_assoc]
    exact (contract U (fun j => c j * ∏ i ∈ Finset.range r, factor (k i) j) (k r)).trans ih

private theorem int_sum {ι : Type*} (U : Finset ι) (g : ι → ℝ → ℝ)
    (hg : ∀ i, Continuous (g i)) :
    (∫ x : ℝ in 0..1, ∑ i ∈ U, g i x) = ∑ i ∈ U, ∫ x : ℝ in 0..1, g i x := by
  classical
  have cont (s : Finset ι) : Continuous (fun x => ∑ i ∈ s, g i x) :=
    continuous_finsetSum s (fun i _ => hg i)
  induction U using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add ((hg i).intervalIntegrable _ _)
      ((cont s).intervalIntegrable _ _), ih]

private theorem G_bound (U : Finset ℕ) (c : ℕ → ℝ)
    (hb : ∀ x ∈ Set.Icc (0 : ℝ) 1, |∑ i ∈ U, c i * x^i| ≤ 1) :
    G U c ≤ 1 := by
  have entry (i j : ℕ) :
      (∫ x : ℝ in 0..1, (c i * c j) * x^(i+j)) =
        c i * c j / ((i : ℝ) + j + 1) := by
    rw [intervalIntegral.integral_const_mul, integral_pow]
    simp [div_eq_mul_inv]
  have expand (x : ℝ) :
      (∑ i ∈ U, c i * x^i)^2 = ∑ i ∈ U, ∑ j ∈ U, (c i * c j) * x^(i+j) := by
    simp only [pow_two, Finset.sum_mul, Finset.mul_sum, pow_add]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have eqn : (∫ x : ℝ in 0..1, (∑ i ∈ U, c i * x^i)^2) = G U c := by
    simp_rw [expand]
    rw [int_sum U (fun i x => ∑ j ∈ U, (c i * c j) * x^(i+j)) (by intro i; fun_prop)]
    apply Finset.sum_congr rfl
    intro i _
    rw [int_sum U (fun j x => (c i * c j) * x^(i+j)) (by intro j; fun_prop)]
    exact Finset.sum_congr rfl fun j _ => entry i j
  have hle : (∫ x : ℝ in 0..1, (∑ i ∈ U, c i * x^i)^2) ≤
      ∫ _x : ℝ in 0..1, (1 : ℝ) := by
    apply intervalIntegral.integral_mono_on (by norm_num)
    · apply Continuous.intervalIntegrable
      fun_prop
    · exact continuous_const.intervalIntegrable _ _
    · intro x hx
      simpa only [← sq, sq_abs, one_pow] using
        mul_self_le_mul_self (abs_nonneg _) (hb x hx)
  simpa [eqn] using hle

private theorem sparse_product (k : ℕ → ℕ) (r : ℕ)
    (hk : ∀ i < r, 6*(i+1)+1 ≤ k i) :
    0 < (∏ i ∈ Finset.range r, factor (k i) 1) ∧
    3 ≤ (4*(r : ℝ)+3) * (∏ i ∈ Finset.range r, factor (k i) 1)^2 := by
  induction r with
  | zero => norm_num
  | succ r ih =>
    obtain ⟨hp, hb⟩ := ih (fun i hi => hk i (by omega))
    have hj : 6*(r : ℝ)+7 ≤ k r := by
      exact_mod_cast (show 6*r+7 ≤ k r by have := hk r (by omega); omega)
    let w : ℝ := (k r : ℝ) - (6*r+7)
    have hw : 0 ≤ w := sub_nonneg.mpr hj
    have hf : factor (k r) 1 = ((k r : ℝ)-1) / ((k r : ℝ)+2) := by
      unfold factor
      norm_num only [Nat.cast_one]
      congr 1 <;> ring
    have hd : 0 < (k r : ℝ)+2 := by positivity
    have hpos : 0 < factor (k r) 1 := by
      rw [hf]
      exact div_pos (by linarith [Nat.cast_nonneg r]) hd
    have gain : 4*(r : ℝ)+3 ≤ (4*(r : ℝ)+7) * (factor (k r) 1)^2 := by
      rw [hf, div_pow, ← mul_div_assoc, le_div_iff₀ (sq_pos_of_pos hd)]
      apply sub_nonneg.mp
      have e : (4*(r : ℝ)+7)*((k r : ℝ)-1)^2 -
          (4*(r : ℝ)+3)*((k r : ℝ)+2)^2 =
          4*w^2 + (24*(r : ℝ)+30)*w + 9 := by dsimp only [w]; ring
      rw [e]
      positivity
    rw [Finset.prod_range_succ]
    refine ⟨mul_pos hp hpos, hb.trans ?_⟩
    have hh := mul_le_mul_of_nonneg_right gain
      (sq_nonneg (∏ i ∈ Finset.range r, factor (k i) 1))
    push_cast
    nlinarith only [hh]

/-- The constant-one bound holds if the signs of the *signed odd shell sums*
can be corrected by roots `k i` in the degree range, with the `(i+1)`st
root at least `6*(i+1)+1`. There is no restriction on the number of nonzero
shells between roots, nor on any even shell. -/
theorem sqrt_degree_of_sparse_sign_changes {n : ℕ}
    (f : Cube (Fin n) → ℝ) (hf : IsBoolean f) (r : ℕ) (k : ℕ → ℕ)
    (hk : ∀ i < r, 6*(i+1)+1 ≤ k i)
    (hcap : ∀ i < r, k i ≤ fourierDegree f)
    (hsign : ∀ j : ℕ, Odd j → 1 < j → j ≤ fourierDegree f →
      0 ≤ shell f j * ∏ i ∈ Finset.range r, ((k i : ℝ) - j)) :
    singletonSum f ≤ Real.sqrt (fourierDegree f) := by
  classical
  by_cases hd0 : fourierDegree f = 0
  · have h := shell_above f (j := 1) (by omega)
    rw [shell_one] at h
    simp [h, hd0]
  by_cases hL : singletonSum f ≤ 0
  · exact hL.trans (Real.sqrt_nonneg _)
  let U := insert 1 (Finset.range (n+1))
  let c (j : ℕ) := if Odd j then shell f j else 0
  have h1 : 1 ∈ U := Finset.mem_insert_self _ _
  have hU (s : Finset (Fin n)) : s.card ∈ U := by
    have h : s.card ≤ n := by simpa using s.card_le_univ
    exact Finset.mem_insert_of_mem (Finset.mem_range.mpr (by omega))
  have bound (t : ℝ) (ht : |t| ≤ 1) : |∑ j ∈ U, c j * t^j| ≤ 1 := by
    have term (j : ℕ) : c j * t^j = (shell f j * t^j - shell f j * (-t)^j)/2 := by
      rcases Nat.even_or_odd j with he | ho
      · have hn : ¬ Odd j := by
          obtain ⟨a, ha⟩ := he
          rintro ⟨b, hb⟩
          omega
        rw [show c j = 0 from if_neg hn, he.neg_pow]
        ring
      · rw [show c j = shell f j from if_pos ho, ho.neg_pow]
        ring
    simp_rw [term]
    simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib]
    have hp := abs_le.mp (full_bound f hf U hU t ht)
    have hn := abs_le.mp (full_bound f hf U hU (-t) (by simpa using ht))
    exact abs_le.mpr ⟨by linarith [hp.1, hn.2], by linarith [hp.2, hn.1]⟩
  let b (j : ℕ) := c j * ∏ i ∈ Finset.range r, factor (k i) j
  let p := ∏ i ∈ Finset.range r, factor (k i) 1
  obtain ⟨hp, hcost⟩ := sparse_product k r hk
  have hc1 : c 1 = singletonSum f := by simp [c, shell_one]
  have hb1 : b 1 = singletonSum f * p := by simp only [b, hc1, p]
  have hn (j : ℕ) : 0 ≤ b j := by
    by_cases he : j = 1
    · subst j
      rw [hb1]
      exact mul_nonneg (le_of_not_ge hL) hp.le
    by_cases ho : Odd j
    · by_cases hd : j ≤ fourierDegree f
      · have hj : 1 < j := by obtain ⟨a, ha⟩ := ho; omega
        have hnum := hsign j ho hj hd
        have hden : 0 < ∏ i ∈ Finset.range r, ((k i : ℝ) + j + 1) :=
          Finset.prod_pos fun i _ => by positivity
        simpa only [b, c, if_pos ho, factor, Finset.prod_div_distrib, mul_div_assoc] using
          div_nonneg hnum hden.le
      · simp [b, c, shell_above f (lt_of_not_ge hd)]
    · simp [b, c, ho]
  by_cases hr : r = 0
  · have hc (j : ℕ) : 0 ≤ c j := by simpa [b, hr] using hn j
    have hsum : singletonSum f ≤ ∑ j ∈ U, c j := by
      rw [← hc1]
      exact Finset.single_le_sum (fun j _ => hc j) h1
    have hu := (abs_le.mp (bound 1 (by norm_num))).2
    have hle : singletonSum f ≤ 1 := hsum.trans (by simpa using hu)
    have hd : (1 : ℝ) ≤ fourierDegree f := by exact_mod_cast (show 1 ≤ fourierDegree f by omega)
    exact hle.trans (by simpa using Real.sqrt_le_sqrt hd)
  have hg : G U b ≤ 1 := (contract_seq U c k r).trans (G_bound U c
    (fun x hx => bound x (by rw [abs_of_nonneg hx.1]; exact hx.2)))
  let e (i j : ℕ) := b i * b j / ((i : ℝ) + j + 1)
  have he (i j : ℕ) : 0 ≤ e i j := div_nonneg (mul_nonneg (hn i) (hn j)) (by positivity)
  have hentry : e 1 1 ≤ G U b := calc
    _ ≤ ∑ j ∈ U, e 1 j := Finset.single_le_sum (fun j _ => he 1 j) h1
    _ ≤ ∑ i ∈ U, ∑ j ∈ U, e i j :=
      Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => he i j) h1
  have hz := hentry.trans hg
  have hs : (singletonSum f * p)^2 ≤ 3 := by
    dsimp only [e] at hz
    rw [hb1] at hz
    norm_num only [Nat.cast_one] at hz
    nlinarith only [hz]
  change 3 ≤ (4*(r : ℝ)+3)*p^2 at hcost
  have hsq : (singletonSum f)^2 ≤ 4*(r : ℝ)+3 := by
    apply (mul_le_mul_iff_of_pos_right (sq_pos_of_pos (show 0 < p from hp))).mp
    simpa only [mul_pow] using hs.trans hcost
  have hr' : r-1 < r := by omega
  have hlast := (hk (r-1) hr').trans (hcap (r-1) hr')
  have hd : 4*(r : ℝ)+3 ≤ fourierDegree f := by
    exact_mod_cast (show 4*r+3 ≤ fourierDegree f by omega)
  calc
    singletonSum f ≤ |singletonSum f| := le_abs_self _
    _ = Real.sqrt ((singletonSum f)^2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ _ := Real.sqrt_le_sqrt (hsq.trans hd)

end SparseShellSigns
```
