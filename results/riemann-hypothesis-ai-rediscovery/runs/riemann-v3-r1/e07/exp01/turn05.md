```lean
open scoped BigOperators

noncomputable def bdGcdKernel (K : ℕ) (u v : ℝ) : ℝ :=
  ∑ j ∈ Finset.range K, ((1 - 1/u) * (1 - 1/v))^(K+j) / (u*v)

theorem bd_kernel_closed (K : ℕ) {u v : ℝ} (hu : 1 ≤ u) (hv : 1 ≤ v) :
    let q := (1 - 1/u) * (1 - 1/v)
    bdGcdKernel K u v = (q^K - q^(K+K)) / (u+v-1) := by
  let q := (1 - 1/u) * (1 - 1/v)
  have hu0 : 0 < u := by linarith
  have hv0 : 0 < v := by linarith
  have hstep : (u+v-1)/(u*v) = 1-q := by
    dsimp [q]
    field_simp [hu0.ne', hv0.ne'] <;> ring
  have hsum (L : ℕ) :
      (∑ j ∈ Finset.range L, q^(K+j)/(u*v)) * (u+v-1) = q^K - q^(K+L) := by
    induction L with
    | zero => simp
    | succ L ih =>
      rw [Finset.sum_range_succ, add_mul, ih, Nat.add_succ, pow_succ]
      calc
        _ = q^K - q^(K+L) + q^(K+L) * ((u+v-1)/(u*v)) := by ring
        _ = _ := by rw [hstep]; ring
  exact (eq_div_iff (show u+v-1 ≠ 0 by linarith)).2 (hsum K)

theorem bd_prob_bound (K : ℕ) {u : ℝ} (hu : 1 ≤ u) :
    (1-1/u)^K ≤ u/(u+(K:ℝ)) := by
  have hp : 0 < u := by linarith
  have hb : 0 ≤ 1-1/u := sub_nonneg.mpr ((div_le_one hp).2 hu)
  induction K with
  | zero => simp [hp.ne']
  | succ k ih =>
    have hk := Nat.cast_nonneg (α := ℝ) k
    have hA : 0 < u+(k:ℝ) := by positivity
    have hB : 0 < u+((k:ℝ)+1) := by positivity
    rw [pow_succ, Nat.cast_succ]
    calc
      _ ≤ u/(u+(k:ℝ)) * (1-1/u) := mul_le_mul_of_nonneg_right ih hb
      _ = (u-1)/(u+(k:ℝ)) := by field_simp [hA.ne', hp.ne'] <;> ring
      _ ≤ _ := by
        apply (div_le_div_iff₀ hA hB).2
        nlinarith only [hk]

theorem bd_kernel_row (K : ℕ) {u v : ℝ} (hu : 1 ≤ u) (hv : 1 ≤ v) :
    bdGcdKernel K u v ≤ (u/v)/(u+(K:ℝ)) := by
  let q := (1-1/u) * (1-1/v)
  have hu0 : 0 < u := by linarith
  have hv0 : 0 < v := by linarith
  have hbu := sub_nonneg.mpr ((div_le_one hu0).2 hu)
  have hbv := sub_nonneg.mpr ((div_le_one hv0).2 hv)
  have hq : 0 ≤ q := mul_nonneg hbu hbv
  have hle : q ≤ 1-1/u :=
    mul_le_of_le_one_right hbu (sub_le_self _ (by positivity))
  rw [bd_kernel_closed K hu hv]
  change (q^K-q^(K+K))/(u+v-1) ≤ _
  calc
    _ ≤ q^K/(u+v-1) := div_le_div_of_nonneg_right
      (sub_le_self _ (pow_nonneg hq _)) (by linarith)
    _ ≤ q^K/v := div_le_div_of_nonneg_left (pow_nonneg hq _) hv0 (by linarith)
    _ ≤ (u/(u+(K:ℝ)))/v := div_le_div_of_nonneg_right
      ((pow_le_pow_left₀ hq hle K).trans (bd_prob_bound K hu)) hv0.le
    _ = _ := by ring

theorem bd_dilate_resolvent {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (N : ℕ) :
    (∑ d ∈ Finset.range N, 1 / ((a * ((d : ℝ) + 1))^2 + t^2)) ≤
      (2/a) * (1/t - 1/(a * (N : ℝ) + t)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    let x := a * ((N : ℝ) + 1)
    let y := a * (N : ℝ) + t
    have hy : 0 < y := by dsimp [y]; positivity
    have hz : 0 < x+t := by dsimp [x]; positivity
    have he : x+t = y+a := by dsimp [x,y]; ring
    have hden : 0 < x^2+t^2 := by positivity
    have hstep : 1/(x^2+t^2) ≤ (2/a) * (1/y - 1/(x+t)) := calc
      _ ≤ 2/(y*(x+t)) := by
        apply (div_le_div_iff₀ hden (mul_pos hy hz)).2
        nlinarith only [sq_nonneg (x-t), mul_nonneg ha.le hz.le,
          show y*(x+t) = (x+t)^2 - a*(x+t) by rw [he]; ring]
      _ = _ := by
        rw [he]
        have hya : y+a ≠ 0 := (add_pos hy ha).ne'
        field_simp [ha.ne', hy.ne', hya] <;> ring
    rw [Finset.sum_range_succ, Nat.cast_succ]
    change _ + 1/(x^2+t^2) ≤ (2/a) * (1/t - 1/(x+t))
    change _ ≤ (2/a) * (1/t - 1/y) at ih
    linarith only [ih, hstep]

theorem bd_kernel_ray (K N : ℕ) (hK : 0 < K) {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (∑ d ∈ Finset.range N,
      bdGcdKernel K ((a*((d:ℝ)+1))^2) ((b*((d:ℝ)+1))^2)) ≤
      2*a/(b^2 * Real.sqrt (K:ℝ)) := by
  let t := Real.sqrt (K:ℝ)
  have hk : 0 < (K:ℝ) := by exact_mod_cast hK
  have ht : 0 < t := Real.sqrt_pos.2 hk
  have ht2 : t^2 = (K:ℝ) := Real.sq_sqrt hk.le
  have hap : 0 < a := by linarith
  have hbp : 0 < b := by linarith
  have hrow (d : ℕ) :
      bdGcdKernel K ((a*((d:ℝ)+1))^2) ((b*((d:ℝ)+1))^2) ≤
        (a^2/b^2) * (1/((a*((d:ℝ)+1))^2+t^2)) := by
    let x : ℝ := (d:ℝ)+1
    have hx : 1 ≤ x := by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) d]
    have hxp : 0 < x := by linarith
    have hax : 1 ≤ (a*x)^2 := one_le_pow₀ (one_le_mul_of_one_le_of_one_le ha hx)
    have hbx : 1 ≤ (b*x)^2 := one_le_pow₀ (one_le_mul_of_one_le_of_one_le hb hx)
    have hr := bd_kernel_row K hax hbx
    have hratio : (a*x)^2/(b*x)^2 = a^2/b^2 := by
      field_simp [hbp.ne', hxp.ne'] <;> ring
    rw [hratio, ← ht2] at hr
    exact hr.trans_eq (by dsimp only [x]; ring)
  have hres := bd_dilate_resolvent hap ht N
  calc
    _ ≤ ∑ d ∈ Finset.range N, (a^2/b^2) * (1/((a*((d:ℝ)+1))^2+t^2)) :=
      Finset.sum_le_sum (fun d _ => hrow d)
    _ = (a^2/b^2) * ∑ d ∈ Finset.range N, 1/((a*((d:ℝ)+1))^2+t^2) := by
      rw [Finset.mul_sum]
    _ ≤ (a^2/b^2) * ((2/a) * (1/t-1/(a*(N:ℝ)+t))) :=
      mul_le_mul_of_nonneg_left hres (by positivity)
    _ ≤ (a^2/b^2) * ((2/a) * (1/t)) := by
      gcongr
      exact sub_le_self _ (by positivity)
    _ = 2*a/(b^2*t) := by field_simp [hap.ne', hbp.ne', ht.ne'] <;> ring

theorem bd_inverse_square_tail {a : ℝ} (ha : 0 < a) (N : ℕ) :
    (∑ j ∈ Finset.range N, 1/(a+(j:ℝ)+1)^2) ≤ 1/a - 1/(a+(N:ℝ)) := by
  induction N with
  | zero => simp
  | succ n ih =>
    let y := a+(n:ℝ)
    have hy : 0 < y := by dsimp [y]; positivity
    have hy1 : 0 < y+1 := by linarith
    have hrec : 1/(y+1)^2 ≤ 1/y - 1/(y+1) := by
      rw [show 1/y - 1/(y+1) = 1/(y*(y+1)) by field_simp [hy.ne', hy1.ne'] <;> ring]
      apply one_div_le_one_div_of_le (mul_pos hy hy1)
      nlinarith only [hy1.le]
    rw [Finset.sum_range_succ, Nat.cast_succ, ← add_assoc]
    change _ ≤ 1/a - 1/y at ih
    change _ + 1/(y+1)^2 ≤ 1/a - 1/(y+1)
    linarith only [ih, hrec]

theorem bd_kernel_small_side (K N B : ℕ) (hK : 0 < K) {a : ℝ} (ha : 1 ≤ a) :
    (∑ j ∈ Finset.range B, ∑ d ∈ Finset.range N,
      bdGcdKernel K ((a*((d:ℝ)+1))^2) (((a+(j:ℝ)+1)*((d:ℝ)+1))^2)) ≤
      2 / Real.sqrt (K:ℝ) := by
  let t := Real.sqrt (K:ℝ)
  have hk : 0 < (K:ℝ) := by exact_mod_cast hK
  have ht : 0 < t := Real.sqrt_pos.2 hk
  have hap : 0 < a := by linarith
  have htail : (∑ j ∈ Finset.range B, 1/(a+(j:ℝ)+1)^2) ≤ 1/a :=
    (bd_inverse_square_tail hap B).trans (sub_le_self _ (by positivity))
  calc
    _ ≤ ∑ j ∈ Finset.range B, (2*a/t) * (1/(a+(j:ℝ)+1)^2) := by
      apply Finset.sum_le_sum
      intro j _
      have hb : 1 ≤ a+(j:ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
      refine (bd_kernel_ray K N hK ha hb).trans_eq ?_
      change 2*a/((a+(j:ℝ)+1)^2*t) = _
      rw [div_mul_div_comm, mul_one, mul_comm t]
    _ = (2*a/t) * ∑ j ∈ Finset.range B, 1/(a+(j:ℝ)+1)^2 := by rw [Finset.mul_sum]
    _ ≤ (2*a/t) * (1/a) := mul_le_mul_of_nonneg_left htail (by positivity)
    _ = 2/t := by field_simp [hap.ne', ht.ne']
```
