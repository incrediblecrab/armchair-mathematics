```lean
namespace ElevenSelector

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

private abbrev I := Fin 11

private noncomputable def score (x : Cube I) : ℝ := ∑ i, sign (x i)

private noncomputable def direction (w : ℤ) (x : Cube I) : ℝ :=
  10560 * score x + (w : ℝ) * character Finset.univ x

private noncomputable def corr (a b c : ℤ) (x : Cube I) : ℝ :=
  character Finset.univ x * score x *
    ((a : ℝ) * score x ^ 4 + (b : ℝ) * score x ^ 2 + (c : ℝ))

private theorem avg_add' {α : Type*} [Fintype α] (f g : α → ℝ) :
    average (fun x => f x + g x) = average f + average g := by
  simp only [average, Finset.sum_add_distrib, mul_add]

private theorem avg_sub' {α : Type*} [Fintype α] (f g : α → ℝ) :
    average (fun x => f x - g x) = average f - average g := by
  simp only [average, Finset.sum_sub_distrib, mul_sub]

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

private theorem corr_zero (h : Cube I → ℝ) (hd : fourierDegree h ≤ 5) (a b c : ℤ) :
    average (fun x => h x * corr a b c x) = 0 := by
  let g (k : ℕ) (x : Cube I) := h x * character Finset.univ x * score x ^ k
  have hc : (Finset.univ : Finset I).card = 11 := by simp [I]
  have z (k : ℕ) (hk : k ≤ 5) : average (g k) = 0 :=
    kill_high h k Finset.univ (by omega)
  have he (x : Cube I) : h x * corr a b c x =
      (a : ℝ) * g 5 x + (b : ℝ) * g 3 x + (c : ℝ) * g 1 x := by
    dsimp only [corr, g]
    ring
  simp_rw [he]
  rw [avg_add', avg_add', cut_avg_scale (a : ℝ) (g 5),
    cut_avg_scale (b : ℝ) (g 3), cut_avg_scale (c : ℝ) (g 1),
    z 5 (by decide), z 3 (by decide), z 1 (by decide)]
  ring

private theorem direction_mean (v : Cube I → ℝ) (hd : fourierDegree v ≤ 10) (w : ℤ) :
    average (fun x => v x * direction w x) = 10560 * singletonSum v := by
  have hL : average (fun x => v x * score x) = singletonSum v := by
    unfold score singletonSum
    simp only [Finset.mul_sum]
    rw [cut_avg_sum Finset.univ (fun i x => v x * sign (x i))]
    apply Finset.sum_congr rfl
    intro i _
    rw [coeffAvg (inferInstance : Fintype (Cube I)) v {i}]
    simp [character]
  have hc : (Finset.univ : Finset I).card = 11 := by simp [I]
  have hz : average (fun x => v x * character Finset.univ x) = 0 := by
    simpa using kill_high v 0 Finset.univ (by omega)
  have he (x : Cube I) : v x * direction w x =
      10560 * (v x * score x) + (w : ℝ) * (v x * character Finset.univ x) := by
    unfold direction
    ring
  simp_rw [he]
  rw [avg_add', cut_avg_scale 10560 (fun x => v x * score x),
    cut_avg_scale (w : ℝ) (fun x => v x * character Finset.univ x), hL, hz]
  ring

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

private def cost (w q a b c s p : ℤ) : ℤ :=
  max |10560*s + w*p| |q - p*s*(a*s^4 + b*s^2 + c)|

private theorem endpoint_numbers :
    enumSum 11 (cost (-4800) 22440 (-7) 770 (-7843)) = 2048*29865 ∧
    enumSum 11 (cost (-12480) 25080 (-5) 550 (-2585)) = 2048*31680 := by
  decide

private theorem zs_cast (b : Bool) : ((zs b : ℤ) : ℝ) = sign b := by
  cases b <;> norm_num [zs, sign]

private theorem cost_cast (w q a b c : ℤ) (x : Cube I) :
    ((cost w q a b c (zsum x) (zprod x) : ℤ) : ℝ) =
      max |direction w x| |(q : ℝ) - corr a b c x| := by
  have hs : ((zsum x : ℤ) : ℝ) = score x := by simp [zsum, score, zs_cast]
  have hp : ((zprod x : ℤ) : ℝ) = character Finset.univ x := by
    simp [zprod, character, zs_cast]
  simp [cost, direction, corr, hs, hp]

private theorem enum_avg (g : ℤ → ℤ → ℤ) (B : ℤ) (he : enumSum 11 g = 2048*B) :
    average (fun x : Cube I => (g (zsum x) (zprod x) : ℝ)) = (B : ℝ) := by
  have hc : Fintype.card (Cube I) = 2048 := by norm_num [Cube, I]
  have hz : (∑ x : Cube I, g (zsum x) (zprod x)) = 2048*B :=
    (enum_spec 11 g).trans he
  have hr : (∑ x : Cube I, (g (zsum x) (zprod x) : ℝ)) = 2048*(B : ℝ) := by
    exact_mod_cast hz
  rw [average, hr, hc]
  norm_num

private theorem certificate (v h : Cube I → ℝ) (hv : fourierDegree v ≤ 10)
    (hh : fourierDegree h ≤ 5) (hb : ∀ x, |v x| + |h x| ≤ 1)
    (w q a b c B : ℤ) (he : enumSum 11 (cost w q a b c) = 2048*B) :
    10560 * singletonSum v + (q : ℝ) * average h ≤ (B : ℝ) := by
  have pt (x : Cube I) :
      v x * direction w x + (q : ℝ) * h x - h x * corr a b c x ≤
        (cost w q a b c (zsum x) (zprod x) : ℝ) := by
    rw [cost_cast]
    let M := max |direction w x| |(q : ℝ) - corr a b c x|
    have hx : |direction w x| ≤ M := le_max_left _ _
    have hy : |(q : ℝ) - corr a b c x| ≤ M := le_max_right _ _
    have hM : 0 ≤ M := (abs_nonneg _).trans hx
    change _ ≤ M
    calc
      _ = v x * direction w x + h x * ((q : ℝ) - corr a b c x) := by ring
      _ ≤ |v x| * |direction w x| + |h x| * |(q : ℝ) - corr a b c x| :=
        add_le_add ((le_abs_self _).trans_eq (abs_mul _ _))
          ((le_abs_self _).trans_eq (abs_mul _ _))
      _ ≤ |v x| * M + |h x| * M := add_le_add
        (mul_le_mul_of_nonneg_left hx (abs_nonneg _))
        (mul_le_mul_of_nonneg_left hy (abs_nonneg _))
      _ = (|v x| + |h x|) * M := (add_mul _ _ _).symm
      _ ≤ 1 * M := mul_le_mul_of_nonneg_right (hb x) hM
      _ = M := one_mul M
  have H := avg_mono' pt
  rw [avg_sub', avg_add', direction_mean v hv w, cut_avg_scale (q : ℝ) h,
    corr_zero h hh a b c, sub_zero, enum_avg _ B he] at H
  exact H

theorem router_endpoints (v h : Cube (Fin 11) → ℝ)
    (hv : fourierDegree v ≤ 10) (hh : fourierDegree h ≤ 5)
    (hb : ∀ x, |v x| + |h x| ≤ 1) :
    singletonSum v + (17/8) * average h ≤ 181/64 ∧
      singletonSum v + (19/8) * average h ≤ 3 := by
  have lo := certificate v h hv hh hb _ _ _ _ _ _ endpoint_numbers.1
  have hi := certificate v h hv hh hb _ _ _ _ _ _ endpoint_numbers.2
  norm_num only [Int.cast_ofNat] at lo hi
  constructor <;> linarith only [lo, hi]

theorem router_line (v h : Cube (Fin 11) → ℝ)
    (hv : fourierDegree v ≤ 10) (hh : fourierDegree h ≤ 5)
    (hb : ∀ x, |v x| + |h x| ≤ 1) (a : ℝ) (ha : 17/8 ≤ a) (ha' : a ≤ 19/8) :
    singletonSum v + a * average h ≤ 175/128 + (11/16)*a := by
  obtain ⟨lo,hi⟩ := router_endpoints v h hv hh hb
  rcases le_total (average h) (11/16) with hm | hm
  · nlinarith only [lo, mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hm)]
  · nlinarith only [hi, mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr hm)]

private theorem degree_scale (h : Cube I → ℝ) (t : ℝ) :
    fourierDegree (fun x => t * h x) ≤ fourierDegree h := by
  classical
  apply Finset.sup_le
  intro s hs
  have hn := (Finset.mem_filter.mp hs).2
  rw [pack_coeff_scale] at hn
  exact Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, right_ne_zero_of_mul hn⟩)

theorem eleven_selector_obstruction (v h : Cube (Fin 11) → ℝ)
    (hv : fourierDegree v ≤ 10) (hh : fourierDegree h ≤ 5)
    (hb : ∀ x, |v x| + |h x| ≤ 1) (a : ℝ) (ha : |a| ≤ 9/4) :
    singletonSum v + a * average h ≤ 373/128 := by
  let t : ℝ := (4/9) * a
  have ht : |t| ≤ 1 := by
    simp only [t, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 4/9 by norm_num)]
    linarith only [ha]
  have hb' (x : Cube I) : |v x| + |t * h x| ≤ 1 := by
    rw [abs_mul]
    have H := mul_le_mul_of_nonneg_right ht (abs_nonneg (h x))
    rw [one_mul] at H
    exact (add_le_add (le_refl |v x|) H).trans (hb x)
  have H := router_line v (fun x => t * h x) hv ((degree_scale h t).trans hh) hb'
    (9/4) (by norm_num) (by norm_num)
  rw [cut_avg_scale t h] at H
  dsimp only [t] at H
  linarith only [H]

end ElevenSelector
```
