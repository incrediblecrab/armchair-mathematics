```lean
namespace ElevenSelector

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

private abbrev I := Fin 11

private noncomputable def score (x : Cube I) : ℝ := ∑ i, sign (x i)

private noncomputable def corr (x : Cube I) : ℝ :=
  -(character Finset.univ x * score x * (score x ^ 2 - 18) * (score x ^ 2 - 75))

private theorem avg_add' {α : Type*} [Fintype α] (f g : α → ℝ) :
    average (fun x => f x + g x) = average f + average g := by
  simp only [average, Finset.sum_add_distrib, mul_add]

private theorem avg_sub' {α : Type*} [Fintype α] (f g : α → ℝ) :
    average (fun x => f x - g x) = average f - average g := by
  simp only [average, Finset.sum_sub_distrib, mul_sub]

private theorem avg_neg' {α : Type*} [Fintype α] (f : α → ℝ) :
    average (fun x => -(f x)) = -average f := by
  simp only [average, Finset.sum_neg_distrib, mul_neg]

private theorem avg_lin {α : Type*} [Fintype α] (a b : ℝ) (f g r : α → ℝ) :
    average (fun x => a * f x + b * g x - r x) =
      a * average f + b * average g - average r := by
  rw [avg_sub' (fun x => a * f x + b * g x) r,
    avg_add' (fun x => a * f x) (fun x => b * g x),
    cut_avg_scale a f, cut_avg_scale b g]

private theorem avg_mono' {α : Type*} [Fintype α] {f g : α → ℝ}
    (h : ∀ x, f x ≤ g x) : average f ≤ average g := by
  unfold average
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => h x) (by positivity)

private theorem kill_high (f : Cube I → ℝ) (k : ℕ) (s : Finset I)
    (hs : fourierDegree f + k < s.card) :
    average (fun x => f x * character s x * score x ^ k) = 0 := by
  classical
  induction k generalizing s with
  | zero =>
    simp only [pow_zero, mul_one]
    rw [← coeffAvg (inferInstance : Fintype (Cube I)) f s]
    by_contra hn
    have hd : s.card ≤ fourierDegree f :=
      Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
    omega
  | succ k ih =>
    let t (i : I) := if i ∈ s then s.erase i else insert i s
    have hc (i : I) (x : Cube I) :
        character s x * sign (x i) = character (t i) x := by
      by_cases hi : i ∈ s
      · dsimp only [t]
        rw [if_pos hi, ch_split hi x]
        calc
          _ = (sign (x i) * sign (x i)) * character (s.erase i) x := by ring
          _ = _ := by rw [pack_sign_sq, one_mul]
      · simp only [t, if_neg hi, ch_ins hi x, mul_comm]
    calc
      _ = average (fun x => ∑ i : I, f x * character (t i) x * score x ^ k) := by
        apply congrArg average
        funext x
        rw [pow_succ]
        change f x * character s x * (score x ^ k * (∑ i : I, sign (x i))) = _
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [← hc]
        ring
      _ = 0 := by
        rw [cut_avg_sum Finset.univ (fun i x => f x * character (t i) x * score x ^ k)]
        apply Finset.sum_eq_zero
        intro i _
        apply ih
        by_cases hi : i ∈ s
        · simp only [t, if_pos hi]
          have := Finset.card_erase_add_one hi
          omega
        · simp only [t, if_neg hi, Finset.card_insert_of_notMem hi]
          omega

private theorem corr_zero (h : Cube I → ℝ) (hd : fourierDegree h ≤ 5) :
    average (fun x => h x * corr x) = 0 := by
  let s : Finset I := Finset.univ
  have hc : s.card = 11 := by simp [s, I]
  have z (k : ℕ) (hk : k ≤ 5) :
      average (fun x => h x * character s x * score x ^ k) = 0 :=
    kill_high h k s (by omega)
  have he (x : Cube I) : h x * corr x =
      -(h x * character s x * score x ^ 5) +
      93 * (h x * character s x * score x ^ 3) -
      1350 * (h x * character s x * score x ^ 1) := by
    dsimp only [corr, s]
    ring
  simp_rw [he]
  rw [avg_sub', avg_add', avg_neg', cut_avg_scale, cut_avg_scale,
    z 5 (by decide), z 3 (by decide), z 1 (by decide)]
  norm_num

private def zs (b : Bool) : ℤ := if b then -1 else 1

private def zsum {n : ℕ} (x : Cube (Fin n)) : ℤ := ∑ i, zs (x i)

private def zprod {n : ℕ} (x : Cube (Fin n)) : ℤ := ∏ i, zs (x i)

private def enumSum : ℕ → (ℤ → ℤ → ℤ) → ℤ
  | 0, g => g 0 1
  | n+1, g =>
    enumSum n (fun s p => g (-1+s) (-p)) + enumSum n (fun s p => g (1+s) p)

private def splitCube (n : ℕ) : Cube (Fin (n+1)) ≃ Bool × Cube (Fin n) where
  toFun x := (x 0, fun i => x i.succ)
  invFun y := Fin.cons y.1 y.2
  left_inv x := by
    funext j
    refine Fin.cases ?_ (fun i => ?_) j <;> rfl
  right_inv y := by cases y; rfl

private theorem enum_spec (n : ℕ) (g : ℤ → ℤ → ℤ) :
    (∑ x : Cube (Fin n), g (zsum x) (zprod x)) = enumSum n g := by
  classical
  induction n generalizing g with
  | zero => simp [zsum, zprod, enumSum, Cube]
  | succ n ih =>
    let G (y : Bool × Cube (Fin n)) :=
      g (zs y.1 + zsum y.2) (zs y.1 * zprod y.2)
    calc
      _ = ∑ x : Cube (Fin (n+1)), G (splitCube n x) := by
        apply Finset.sum_congr rfl
        intro x _
        unfold zsum zprod
        rw [Fin.sum_univ_succ, Fin.prod_univ_succ]
        rfl
      _ = ∑ y, G y := (splitCube n).sum_comp G
      _ = _ := by
        rw [Fintype.sum_prod_type, Fintype.sum_bool, enumSum]
        rw [← ih (fun s p => g (-1+s) (-p)), ← ih (fun s p => g (1+s) p)]
        simp [G, zs, add_comm]

private def cost (s p : ℤ) : ℤ :=
  let c := -(p*s*(s^2-18)*(s^2-75))
  max (1000 * |s+p|) |2250-c|

private theorem numeric : enumSum 11 cost < 2961*2048 := by decide

private theorem zs_cast (b : Bool) : ((zs b : ℤ) : ℝ) = sign b := by
  cases b <;> norm_num [zs, sign]

private theorem cost_cast (x : Cube I) :
    ((cost (zsum x) (zprod x) : ℤ) : ℝ) =
      max (1000 * |score x + character Finset.univ x|) |2250 - corr x| := by
  have hs : ((zsum x : ℤ) : ℝ) = score x := by simp [zsum, score, zs_cast]
  have hp : ((zprod x : ℤ) : ℝ) = character Finset.univ x := by
    simp [zprod, character, zs_cast]
  simp [cost, corr, hs, hp]

private theorem intAvg {α : Type*} [Fintype α] (g : α → ℤ) (b : ℤ)
    (hn : 0 < Fintype.card α)
    (hz : (∑ x, g x) < b * (Fintype.card α : ℤ)) :
    average (fun x => (g x : ℝ)) < (b : ℝ) := by
  have hr : (∑ x, (g x : ℝ)) < (b : ℝ) * (Fintype.card α : ℝ) := by
    exact_mod_cast hz
  have hn' : (0 : ℝ) < Fintype.card α := by exact_mod_cast hn
  simpa only [average, div_eq_mul_inv, mul_comm] using (div_lt_iff₀ hn').2 hr

private theorem cost_lt :
    average (fun x : Cube I => ((cost (zsum x) (zprod x) : ℤ) : ℝ)) < 2961 := by
  have hc : Fintype.card (Cube I) = 2048 := by norm_num [Cube, I]
  have hz : (∑ x : Cube I, cost (zsum x) (zprod x)) <
      2961 * (Fintype.card (Cube I) : ℤ) := by
    rw [hc, enum_spec 11 cost]
    exact numeric
  exact intAvg (fun x : Cube I => cost (zsum x) (zprod x)) 2961 (by omega) hz

private theorem atNineQuarters (v h : Cube I → ℝ)
    (hv : fourierDegree v ≤ 10) (hz : average (fun x => h x * corr x) = 0)
    (hb : ∀ x, |v x| + |h x| ≤ 1) :
    singletonSum v + (9/4) * average h < 2961/1000 := by
  have hL : average (fun x => v x * score x) = singletonSum v := by
    unfold score singletonSum
    simp only [Finset.mul_sum]
    rw [cut_avg_sum Finset.univ (fun i x => v x * sign (x i))]
    apply Finset.sum_congr rfl
    intro i _
    rw [coeffAvg (inferInstance : Fintype (Cube I)) v {i}]
    simp [character]
  have hc : (Finset.univ : Finset I).card = 11 := by simp [I]
  have htop : average (fun x => v x * character Finset.univ x) = 0 := by
    simpa using kill_high v 0 Finset.univ (by omega)
  have hL' : average (fun x => v x * (score x + character Finset.univ x)) =
      singletonSum v := by
    simp_rw [mul_add]
    rw [avg_add', hL, htop, add_zero]
  have pt (x : Cube I) :
      1000 * (v x * (score x + character Finset.univ x)) + 2250 * h x -
        h x * corr x ≤ ((cost (zsum x) (zprod x) : ℤ) : ℝ) := by
    let u := score x + character Finset.univ x
    let B : ℝ := ((cost (zsum x) (zprod x) : ℤ) : ℝ)
    have hD : 1000 * |u| ≤ B := by
      dsimp only [B, u]
      rw [cost_cast]
      exact le_max_left _ _
    have hC : |2250 - corr x| ≤ B := by
      dsimp only [B]
      rw [cost_cast]
      exact le_max_right _ _
    have hB : 0 ≤ B := (abs_nonneg _).trans hC
    have hx : v x * u ≤ |v x| * |u| := (le_abs_self _).trans_eq (abs_mul _ _)
    have hy : h x * (2250-corr x) ≤ |h x| * |2250-corr x| :=
      (le_abs_self _).trans_eq (abs_mul _ _)
    change 1000 * (v x * u) + 2250 * h x - h x * corr x ≤ B
    calc
      _ ≤ |v x| * (1000 * |u|) + |h x| * |2250-corr x| := by
        nlinarith only [hx, hy]
      _ ≤ |v x| * B + |h x| * B := add_le_add
        (mul_le_mul_of_nonneg_left hD (abs_nonneg _))
        (mul_le_mul_of_nonneg_left hC (abs_nonneg _))
      _ = (|v x| + |h x|) * B := (add_mul _ _ _).symm
      _ ≤ 1 * B := mul_le_mul_of_nonneg_right (hb x) hB
      _ = B := one_mul B
  have he := avg_lin 1000 2250
    (fun x : Cube I => v x * (score x + character Finset.univ x)) h
    (fun x => h x * corr x)
  rw [hL', hz, sub_zero] at he
  have H := lt_of_le_of_lt (avg_mono' pt) cost_lt
  rw [he] at H
  linarith only [H]

/-- Eleven selectors cannot give the degree-nine violation even if the inner
singleton gain is raised from `17/8` to `9/4`, on either orientation. -/
theorem eleven_selector_obstruction (v h : Cube (Fin 11) → ℝ)
    (hv : fourierDegree v ≤ 10) (hh : fourierDegree h ≤ 5)
    (hb : ∀ x, |v x| + |h x| ≤ 1) (a : ℝ) (ha : |a| ≤ 9/4) :
    singletonSum v + a * average h < 2961/1000 := by
  let t : ℝ := (4/9) * a
  have ht : |t| ≤ 1 := by
    simp only [t, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 4/9 by norm_num)]
    linarith only [ha]
  have hb' (x : Cube I) : |v x| + |t * h x| ≤ 1 := by
    rw [abs_mul]
    have H := mul_le_mul_of_nonneg_right ht (abs_nonneg (h x))
    rw [one_mul] at H
    exact (add_le_add_left H _).trans (hb x)
  have hz : average (fun x => (t * h x) * corr x) = 0 := by
    simp only [mul_assoc]
    rw [cut_avg_scale t (fun x => h x * corr x), corr_zero h hh, mul_zero]
  have H := atNineQuarters v (fun x => t * h x) hv hz hb'
  rw [cut_avg_scale t h] at H
  dsimp only [t] at H
  linarith only [H]

end ElevenSelector
```
