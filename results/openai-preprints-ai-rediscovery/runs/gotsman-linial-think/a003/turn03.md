```lean
noncomputable def qrMean {n : ℕ} (f : Cube n → ℝ) : ℝ :=
  (∑ x, f x) / (2 : ℝ)^n

noncomputable def qrLinear {n : ℕ} (c : ℝ) (a : Fin n → ℝ) (x : Cube n) : ℝ :=
  c + ∑ i, a i * cubeCoord x i

noncomputable def qrQuadratic {n : ℕ} (c : ℝ) (a : Fin n → ℝ)
    (b : Fin n → Fin n → ℝ) (x : Cube n) : ℝ :=
  qrLinear c a x + ∑ i, ∑ j, b i j * cubeCoord x j * cubeCoord x i

noncomputable def qrTail {n : ℕ} (q : Cube n → ℝ) : ℕ → ℝ → ℝ
  | 0, t => if 0 ≤ t then 1 else 0
  | m+1, t => qrMean (fun x => qrTail q m (t + q x))

private theorem qrMean_const {n : ℕ} (c : ℝ) :
    qrMean (n := n) (fun _ => c) = c := by
  classical
  have hc : Fintype.card (Cube n) = 2^n := by simp [Cube, Fintype.card_pi]
  simp only [qrMean, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc,
    Nat.cast_pow, Nat.cast_ofNat] <;> field_simp <;> ring

private theorem qrMean_add {n : ℕ} (f g : Cube n → ℝ) :
    qrMean (fun x => f x + g x) = qrMean f + qrMean g := by
  simp only [qrMean, Finset.sum_add_distrib, add_div]

private theorem qrMean_mul {n : ℕ} (c : ℝ) (f : Cube n → ℝ) :
    qrMean (fun x => c * f x) = c * qrMean f := by
  simp only [qrMean, ← Finset.mul_sum, mul_div_assoc]

private theorem qrMean_neg {n : ℕ} (f : Cube n → ℝ) :
    qrMean (fun x => -f x) = -qrMean f := by
  simp only [qrMean, Finset.sum_neg_distrib, div_eq_mul_inv, neg_mul]

private theorem qrMean_mono {n : ℕ} {f g : Cube n → ℝ} (h : ∀ x, f x ≤ g x) :
    qrMean f ≤ qrMean g := by
  unfold qrMean
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (by positivity)

private theorem qrMean_nonneg {n : ℕ} {f : Cube n → ℝ} (h : ∀ x, 0 ≤ f x) :
    0 ≤ qrMean f := by
  unfold qrMean
  exact div_nonneg (Finset.sum_nonneg fun x _ => h x) (by positivity)

private theorem qrMean_cs {n : ℕ} (f g : Cube n → ℝ) :
    (qrMean (fun x => f x * g x))^2 ≤
      qrMean (fun x => (f x)^2) * qrMean (fun x => (g x)^2) := by
  classical
  have h : (∑ x, f x * g x)^2 ≤ (∑ x, (f x)^2) * ∑ x, (g x)^2 := by
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
  simpa only [qrMean, div_pow, div_mul_div_comm, ← sq] using
    div_le_div_of_nonneg_right h (show 0 ≤ ((2 : ℝ)^n)^2 by positivity)

private theorem qrMean_split {n : ℕ} (f : Cube (n+1) → ℝ) :
    qrMean f = qrMean (fun x : Cube n => (f (Fin.cons false x) + f (Fin.cons true x))/2) := by
  classical
  unfold qrMean
  rw [← (blockSplitCube n).sum_comp f, Fintype.sum_prod_type]
  change (∑ s : Bool, ∑ x : Cube n, f (Fin.cons s x)) / _ = _
  simp only [Fintype.sum_bool, div_eq_mul_inv, ← Finset.sum_mul,
    Finset.sum_add_distrib, pow_succ]
  field_simp <;> ring

private def qrFourth {n : ℕ} (k : ℝ) (f : Cube n → ℝ) : Prop :=
  qrMean (fun x => (f x)^4) ≤ (k * qrMean (fun x => (f x)^2))^2

private noncomputable def qrMom {n : ℕ} (f : Cube n → ℝ) (r : ℕ) : ℝ :=
  qrMean (fun x => (f x)^r)

private noncomputable def qrMix {n : ℕ} (g h : Cube n → ℝ) : ℝ :=
  qrMean (fun x => (g x)^2 * (h x)^2)

section
set_option maxHeartbeats 3200000
attribute [local irreducible] qrMean

private theorem qrMix_cs {n : ℕ} (g h : Cube n → ℝ) :
    (qrMix g h)^2 ≤ qrMom g 4 * qrMom h 4 := by
  have e (w : Cube n → ℝ) :
      qrMean (fun x => ((w x)^2)^2) = qrMom w 4 := by
    unfold qrMom
    apply congrArg (qrMean (n := n))
    funext x
    ring
  calc
    (qrMix g h)^2 ≤ qrMean (fun x => ((g x)^2)^2) * qrMean (fun x => ((h x)^2)^2) :=
      qrMean_cs (n := n) (fun x => (g x)^2) (fun x => (h x)^2)
    _ = _ := by rw [e g, e h]

private theorem qrMom_split_pow {n : ℕ} (f : Cube (n+1) → ℝ) (g h : Cube n → ℝ)
    (r : ℕ) (hm : ∀ x, f (Fin.cons false x) = g x - h x)
    (hp : ∀ x, f (Fin.cons true x) = g x + h x) :
    qrMom f r = qrMean (fun x => ((g x - h x)^r + (g x + h x)^r)/2) := by
  calc
    qrMom f r = qrMean (fun x : Cube n =>
        ((f (Fin.cons false x))^r + (f (Fin.cons true x))^r)/2) :=
      qrMean_split (fun x => (f x)^r)
    _ = _ := by
      apply congrArg (qrMean (n := n))
      funext x
      rw [hm x, hp x]

private theorem qrMom_split_two {n : ℕ} (f : Cube (n+1) → ℝ) (g h : Cube n → ℝ)
    (hm : ∀ x, f (Fin.cons false x) = g x - h x)
    (hp : ∀ x, f (Fin.cons true x) = g x + h x) :
    qrMom f 2 = qrMom g 2 + qrMom h 2 := by
  calc
    qrMom f 2 = qrMean (fun x => ((g x - h x)^2 + (g x + h x)^2)/2) :=
      qrMom_split_pow f g h 2 hm hp
    _ = qrMean (fun x => (g x)^2 + (h x)^2) := by
      apply congrArg (qrMean (n := n))
      funext x
      ring
    _ = _ := qrMean_add (fun x : Cube n => (g x)^2) (fun x => (h x)^2)

private theorem qrMom_split_four {n : ℕ} (f : Cube (n+1) → ℝ) (g h : Cube n → ℝ)
    (hm : ∀ x, f (Fin.cons false x) = g x - h x)
    (hp : ∀ x, f (Fin.cons true x) = g x + h x) :
    qrMom f 4 = qrMom g 4 + 6 * qrMix g h + qrMom h 4 := by
  calc
    qrMom f 4 = qrMean (fun x => ((g x - h x)^4 + (g x + h x)^4)/2) :=
      qrMom_split_pow f g h 4 hm hp
    _ = qrMean (fun x => (g x)^4 + 6*((g x)^2*(h x)^2) + (h x)^4) := by
      apply congrArg (qrMean (n := n))
      funext x
      ring
    _ = qrMean (fun x => (g x)^4 + 6*((g x)^2*(h x)^2)) + qrMom h 4 :=
      qrMean_add (fun x : Cube n => (g x)^4 + 6*((g x)^2*(h x)^2)) (fun x => (h x)^4)
    _ = (qrMom g 4 + qrMean (fun x => 6*((g x)^2*(h x)^2))) + qrMom h 4 :=
      congrArg (fun z : ℝ => z + qrMom h 4)
        (qrMean_add (fun x : Cube n => (g x)^4) (fun x => 6*((g x)^2*(h x)^2)))
    _ = _ := congrArg (fun z : ℝ => qrMom g 4 + z + qrMom h 4)
      (qrMean_mul 6 (fun x : Cube n => (g x)^2*(h x)^2))

private theorem qrFourth_scalar (k G H M U V : ℝ)
    (hk : 0 ≤ k) (hG : 0 ≤ G) (hH : 0 ≤ H) (hM : 0 ≤ M) (hV0 : 0 ≤ V)
    (hU : U ≤ (3*k*G)^2) (hV : V ≤ (k*H)^2) (hmix : M^2 ≤ U*V) :
    U + 6*M + V ≤ (3*k*(G+H))^2 := by
  have hcs : M^2 ≤ ((3*k*G)*(k*H))^2 := calc
    M^2 ≤ U*V := hmix
    _ ≤ (3*k*G)^2 * (k*H)^2 := mul_le_mul hU hV hV0 (sq_nonneg _)
    _ = _ := by ring
  have hc : M ≤ (3*k*G)*(k*H) :=
    (sq_le_sq₀ hM (show 0 ≤ (3*k*G)*(k*H) by positivity)).mp hcs
  calc
    U + 6*M + V ≤ (3*k*G)^2 + 6*((3*k*G)*(k*H)) + (k*H)^2 :=
      add_le_add (add_le_add hU (mul_le_mul_of_nonneg_left hc (by norm_num))) hV
    _ ≤ _ := by nlinarith only [sq_nonneg (k*H)]

private theorem qrFourth_step {n : ℕ} (f : Cube (n+1) → ℝ) (g h : Cube n → ℝ)
    (k : ℝ) (hk : 0 ≤ k)
    (hm : ∀ x, f (Fin.cons false x) = g x - h x)
    (hp : ∀ x, f (Fin.cons true x) = g x + h x)
    (hg : qrFourth (3*k) g) (hh : qrFourth k h) : qrFourth (3*k) f := by
  have hn2 (w : Cube n → ℝ) : 0 ≤ qrMom w 2 :=
    qrMean_nonneg (f := fun x : Cube n => (w x)^2) (fun x => sq_nonneg (w x))
  have hn4 : 0 ≤ qrMom h 4 :=
    qrMean_nonneg (f := fun x : Cube n => (h x)^4) (fun x => by positivity)
  have hnM : 0 ≤ qrMix g h :=
    qrMean_nonneg (f := fun x : Cube n => (g x)^2*(h x)^2)
      (fun x => mul_nonneg (sq_nonneg (g x)) (sq_nonneg (h x)))
  change qrMom f 4 ≤ (3*k * qrMom f 2)^2
  rw [qrMom_split_four f g h hm hp, qrMom_split_two f g h hm hp]
  exact qrFourth_scalar k (qrMom g 2) (qrMom h 2) (qrMix g h) (qrMom g 4) (qrMom h 4)
    hk (hn2 g) (hn2 h) hnM hn4 hg hh (qrMix_cs g h)

end

private theorem qrCoord_cons_false {n : ℕ} (x : Cube n) :
    cubeCoord (Fin.cons false x) 0 = -1 := by simp [cubeCoord]

private theorem qrCoord_cons_true {n : ℕ} (x : Cube n) :
    cubeCoord (Fin.cons true x) 0 = 1 := by simp [cubeCoord]

private theorem qrCoord_cons_succ {n : ℕ} (s : Bool) (x : Cube n) (i : Fin n) :
    cubeCoord (Fin.cons s x) i.succ = cubeCoord x i := by simp [cubeCoord]

private theorem qrLinear_fourth : ∀ (n : ℕ) (c : ℝ) (a : Fin n → ℝ),
    qrFourth 3 (qrLinear c a) := by
  intro n
  induction n with
  | zero =>
    intro c a
    simp [qrFourth, qrLinear, qrMean, Cube] <;>
      nlinarith only [sq_nonneg (c^2)]
  | succ n ih =>
    intro c a
    rw [show (3 : ℝ) = 3*1 by norm_num]
    apply qrFourth_step _ (qrLinear c (fun i : Fin n => a i.succ))
      (fun _ => a 0) 1 (by norm_num)
    · intro x
      simp only [qrLinear, Fin.sum_univ_succ, qrCoord_cons_false, qrCoord_cons_succ,
        mul_neg_one]
      ring
    · intro x
      simp only [qrLinear, Fin.sum_univ_succ, qrCoord_cons_true, qrCoord_cons_succ,
        mul_one]
      ring
    · simpa only [mul_one] using ih c (fun i => a i.succ)
    · simp only [qrFourth, qrMean_const, one_mul]
      exact le_of_eq (by ring)

private theorem qrQuadratic_fourth : ∀ (n : ℕ) (c : ℝ) (a : Fin n → ℝ)
    (b : Fin n → Fin n → ℝ), qrFourth 9 (qrQuadratic c a b) := by
  intro n
  induction n with
  | zero =>
    intro c a b
    simp [qrFourth, qrQuadratic, qrLinear, qrMean, Cube] <;>
      nlinarith only [sq_nonneg (c^2)]
  | succ n ih =>
    intro c a b
    rw [show (9 : ℝ) = 3*3 by norm_num]
    apply qrFourth_step _
      (qrQuadratic (c+b 0 0) (fun i : Fin n => a i.succ)
        (fun i j : Fin n => b i.succ j.succ))
      (qrLinear (a 0) (fun i : Fin n => b 0 i.succ + b i.succ 0)) 3 (by norm_num)
    · intro x
      simp only [qrQuadratic, qrLinear, Fin.sum_univ_succ, qrCoord_cons_false,
        qrCoord_cons_succ, mul_neg_one, neg_mul, add_mul,
        Finset.sum_add_distrib, Finset.sum_neg_distrib]
      ring
    · intro x
      simp only [qrQuadratic, qrLinear, Fin.sum_univ_succ, qrCoord_cons_true,
        qrCoord_cons_succ, mul_one, add_mul, Finset.sum_add_distrib]
      ring
    · simpa only [show (3 : ℝ)*3 = 9 by norm_num] using
        ih (c+b 0 0) (fun i => a i.succ) (fun i j => b i.succ j.succ)
    · exact qrLinear_fourth _ _ _

private theorem qr_upper_cluster {n : ℕ} (q : Cube n → ℝ)
    (h1 : qrMean q = 0) (h2 : qrMean (fun x => (q x)^2) = 1)
    (h4 : qrMean (fun x => (q x)^4) ≤ 81) :
    (1/8192 : ℝ) ≤ qrMean (fun x => if 1/128 ≤ q x then 1 else 0) := by
  have ha (v : ℝ) : v^2 ≤ 18*|v| + (1/324)*v^4 := by
    by_cases h : |v| ≤ 18
    · nlinarith only [mul_nonneg (abs_nonneg v) (sub_nonneg.mpr h),
        sq_abs v, sq_nonneg (v^2)]
    · have hs : (18 : ℝ)^2 ≤ |v|^2 :=
        pow_le_pow_left₀ (by norm_num) (le_of_not_ge h) 2
      rw [sq_abs] at hs
      nlinarith only [mul_nonneg (sq_nonneg v) (sub_nonneg.mpr hs), abs_nonneg v]
  have hb (v : ℝ) : |v|+v ≤ (1/64) +
      128*(if (1/128 : ℝ) ≤ v then (1 : ℝ) else 0) + (1/128)*v^2 := by
    split_ifs with h
    · rw [abs_of_nonneg (show 0 ≤ v by linarith)]
      nlinarith only [sq_nonneg (v-128)]
    · by_cases hs : 0 ≤ v
      · rw [abs_of_nonneg hs]
        linarith [sq_nonneg v]
      · rw [abs_of_neg (lt_of_not_ge hs)]
        linarith [sq_nonneg v]
  have m1 := qrMean_mono (fun x => ha (q x))
  have m2 := qrMean_mono (fun x => hb (q x))
  simp only [qrMean_add, qrMean_mul, qrMean_const, h1, h2] at m1 m2
  linarith only [m1, m2, h4]

private theorem qrTail_mono {n : ℕ} (q : Cube n → ℝ) (m : ℕ) :
    Monotone (qrTail q m) := by
  induction m with
  | zero =>
    intro s t h
    change (if 0 ≤ s then (1 : ℝ) else 0) ≤ (if 0 ≤ t then 1 else 0)
    split_ifs <;> linarith
  | succ m ih =>
    intro s t h
    exact qrMean_mono (fun x => ih (add_le_add h (le_refl (q x))))

theorem quadratic_replica_window {n : ℕ} (c : ℝ) (a : Fin n → ℝ)
    (b : Fin n → Fin n → ℝ)
    (hmean : qrMean (qrQuadratic c a b) = 0)
    (hvar : qrMean (fun x => (qrQuadratic c a b x)^2) = 1)
    (m : ℕ) (t : ℝ) :
    ((m : ℝ)+1) * (qrTail (qrQuadratic c a b) m (t+1/128) -
      qrTail (qrQuadratic c a b) m (t-1/128))^2 ≤ 32768 := by
  classical
  let q := qrQuadratic c a b
  let p : Cube n → ℝ := fun _ => 1/(2 : ℝ)^n
  have wt (f : Cube n → ℝ) : qrMean f = ∑ x, p x * f x := by
    dsimp only [p, qrMean]
    rw [← Finset.mul_sum]
    ring
  have hprob : ∑ x, p x = 1 := by
    simpa only [mul_one] using (wt (fun _ => 1)).symm.trans (qrMean_const 1)
  have hnon (x : Cube n) : 0 ≤ p x := by dsimp [p]; positivity
  have hfour : qrMean (fun x => (q x)^4) ≤ 81 := by
    have hh := qrQuadratic_fourth n c a b
    unfold qrFourth at hh
    rw [hvar] at hh
    norm_num at hh
    exact hh
  have hpos := qr_upper_cluster q hmean hvar hfour
  have neg2 (v : ℝ) : (-v)^2 = v^2 := by ring
  have neg4 (v : ℝ) : (-v)^4 = v^4 := by ring
  have hneg := qr_upper_cluster (fun x => -q x)
    (by simpa only [qrMean_neg, neg_eq_zero] using hmean)
    (by simpa only [neg2] using hvar) (by simpa only [neg4] using hfour)
  let L : Cube n → Prop := fun x => 1/128 ≤ -q x
  let H : Cube n → Prop := fun x => 1/128 ≤ q x
  have hL : (1/8192 : ℝ) ≤ ∑ x, if L x then p x else 0 := by
    rw [wt] at hneg
    simpa only [L, mul_ite, mul_one, mul_zero] using hneg
  have hH : (1/8192 : ℝ) ≤ ∑ x, if H x then p x else 0 := by
    rw [wt] at hpos
    simpa only [H, mul_ite, mul_one, mul_zero] using hpos
  have hf (k : ℕ) (s : ℝ) :
      qrTail q (k+1) s = ∑ x, p x * qrTail q k (s+q x) := wt _
  have hstep (k : ℕ) (s : ℝ) : (qrTail q (k+1) s)^2 +
      (1/32768 : ℝ)*(qrTail q k (s+1/128) - qrTail q k (s + -(1/128)))^2 ≤
      ∑ x, p x * (qrTail q k (s+q x))^2 := by
    have hh := block_two_cluster_variance p (fun x => qrTail q k (s+q x)) L H
      (1/8192) (qrTail q k (s + -(1/128))) (qrTail q k (s+1/128)) hprob hnon
      (qrTail_mono q k (by linarith)) hL hH
      (fun x hx => qrTail_mono q k (by change 1/128 ≤ -q x at hx; linarith))
      (fun x hx => qrTail_mono q k (by change 1/128 ≤ q x at hx; linarith))
    rw [hf]
    simpa only [show (1/8192 : ℝ)/4 = 1/32768 by norm_num] using hh
  have hb (s : ℝ) : (qrTail q 0 s)^2 ≤ 1 := by
    simp only [qrTail]
    split_ifs <;> norm_num
  have gain := block_convolution_gain p q hprob hnon (qrTail q)
    (1/32768) (-(1/128)) (1/128) (by norm_num) hb hf hstep m t
  change ((m : ℝ)+1) * (qrTail q m (t+1/128) - qrTail q m (t-1/128))^2 ≤ 32768
  rw [sub_eq_add_neg t]
  linarith only [gain, sq_nonneg (qrTail q (m+1) t)]
```
