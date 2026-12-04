```lean
section
set_option maxHeartbeats 2000000

noncomputable def orderedCubeMean {n : ℕ} (F : Cube n → ℝ) : ℝ :=
  (∑ x, F x) / (2 : ℝ)^n

private theorem oc_mono {n : ℕ} {F G : Cube n → ℝ} (h : ∀ x, F x ≤ G x) :
    orderedCubeMean F ≤ orderedCubeMean G :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (by positivity)

private theorem oc_const {n : ℕ} (c : ℝ) :
    orderedCubeMean (fun _ : Cube n => c) = c := by
  classical
  have hc : Fintype.card (Cube n) = 2^n := by simp [Cube, Fintype.card_pi]
  simp only [orderedCubeMean, Finset.sum_const, Finset.card_univ, hc, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat]
  field_simp <;> ring

private theorem oc_add {n : ℕ} (F G : Cube n → ℝ) :
    orderedCubeMean (fun x => F x + G x) = orderedCubeMean F + orderedCubeMean G := by
  simp only [orderedCubeMean, Finset.sum_add_distrib, add_div]

private theorem oc_sub {n : ℕ} (F G : Cube n → ℝ) :
    orderedCubeMean (fun x => F x - G x) = orderedCubeMean F - orderedCubeMean G := by
  simp only [orderedCubeMean, Finset.sum_sub_distrib, sub_div]

private theorem oc_mul {n : ℕ} (a : ℝ) (F : Cube n → ℝ) :
    orderedCubeMean (fun x => a * F x) = a * orderedCubeMean F := by
  simp only [orderedCubeMean, ← Finset.mul_sum, mul_div_assoc]

private theorem oc_split {n : ℕ} (F : Cube (n+1) → ℝ) :
    orderedCubeMean F =
      (orderedCubeMean (fun x => F (Fin.cons false x)) +
       orderedCubeMean (fun x => F (Fin.cons true x))) / 2 := by
  classical
  unfold orderedCubeMean
  rw [← (blockSplitCube n).sum_comp F, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [blockSplitCube, Equiv.coe_fn_mk, pow_succ]
  field_simp <;> ring

private noncomputable def ocClip (y : ℝ) : ℝ := max (-1) (min 1 y)

private theorem oc_clip_sq (y v : ℝ) (hv : |v| ≤ 1) :
    (ocClip y - v)^2 ≤ (y-v)^2 := by
  obtain ⟨hl, hu⟩ := abs_le.mp hv
  by_cases h : y ≤ -1
  · rw [ocClip, min_eq_right (by linarith), max_eq_left h]
    nlinarith only [mul_nonneg (show 0 ≤ -1-y by linarith)
      (show 0 ≤ 1+2*v-y by linarith)]
  · by_cases k : 1 ≤ y
    · rw [ocClip, min_eq_left k, max_eq_right (by norm_num)]
      nlinarith only [mul_nonneg (show 0 ≤ y-1 by linarith)
        (show 0 ≤ y+1-2*v by linarith)]
    · rw [ocClip, min_eq_right (by linarith), max_eq_right (by linarith)]

private theorem oc_step (t z a v w : ℝ) (ha : a^2 = 1)
    (hv : |v| ≤ 1) (hw : |w| ≤ 1) :
    2*t*a*v - 4*|w-v| - (z-v)^2 ≤
      -(ocClip (z+t*a)-w)^2 + (2*t*a*z+t^2) := by
  let c := ocClip (z+t*a)
  have hc : |c| ≤ 1 := abs_le.mpr
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hfac : |2*c-v-w| ≤ 4 := by
    obtain ⟨c₁,c₂⟩ := abs_le.mp hc
    obtain ⟨v₁,v₂⟩ := abs_le.mp hv
    obtain ⟨w₁,w₂⟩ := abs_le.mp hw
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hd : (c-w)^2 - (c-v)^2 ≤ |w-v| * 4 := calc
    _ = (v-w)*(2*c-v-w) := by ring
    _ ≤ |(v-w)*(2*c-v-w)| := le_abs_self _
    _ = |w-v| * |2*c-v-w| := by rw [abs_mul, abs_sub_comm v w]
    _ ≤ _ := mul_le_mul_of_nonneg_left hfac (abs_nonneg _)
  have hs : (t*a)^2 = t^2 := by rw [mul_pow, ha, mul_one]
  dsimp only [c] at hd
  nlinarith only [hd, hs, oc_clip_sq (z+t*a) v hv]

private noncomputable def ocScore {n : ℕ} (t z : ℝ) (σ : Fin n → ℝ)
    (v : Fin (n+1) → ℝ) (x : Cube n) : ℝ :=
  2*t*(∑ i : Fin n, (σ i * cubeCoord x i) * v i.castSucc) -
    4*(∑ i : Fin n, |v i.succ - v i.castSucc|) - (z-v 0)^2

private theorem oc_game (t : ℝ) : ∀ (n : ℕ) (z : ℝ) (σ : Fin n → ℝ)
    (_ : ∀ i, |σ i| = 1) (v : Cube n → Fin (n+1) → ℝ)
    (_ : ∀ x j, |v x j| ≤ 1),
    orderedCubeMean (fun x => ocScore t z σ (v x) x) ≤ (n : ℝ)*t^2 := by
  intro n
  induction n with
  | zero =>
    intro z σ hσ v hv
    calc
      _ ≤ orderedCubeMean (fun _ : Cube 0 => (0 : ℝ)) := oc_mono fun x => by
        simp [ocScore, sq_nonneg]
      _ = _ := by rw [oc_const]; simp
  | succ n ih =>
    intro z σ hσ v hv
    let bit (b : Bool) : ℝ := if b then 1 else -1
    have side (b : Bool) :
        orderedCubeMean (fun x : Cube n =>
          ocScore t z σ (v (Fin.cons b x)) (Fin.cons b x)) ≤
            (n : ℝ)*t^2 + (2*t*(σ 0 * bit b)*z + t^2) := by
      let a := σ 0 * bit b
      let s (i : Fin n) := σ i.succ
      let w (x : Cube n) (j : Fin (n+1)) := v (Fin.cons b x) j.succ
      have ha' : |a| = 1 := by cases b <;> simp [a, bit, hσ]
      have ha : a^2 = 1 := by rw [← sq_abs, ha']; norm_num
      have I := ih (ocClip (z+t*a)) s (fun i => hσ i.succ) w (fun x j => hv _ _)
      calc
        _ ≤ orderedCubeMean (fun x : Cube n =>
              ocScore t (ocClip (z+t*a)) s (w x) x + (2*t*a*z+t^2)) := by
          apply oc_mono
          intro x
          let v₀ := v (Fin.cons b x) 0
          let v₁ := w x 0
          let R := ∑ i : Fin n, (s i * cubeCoord x i) * w x i.castSucc
          let T := ∑ i : Fin n, |w x i.succ - w x i.castSucc|
          have H := oc_step t z a v₀ v₁ ha (hv _ _) (hv _ _)
          simp only [ocScore, Fin.sum_univ_succ, cubeCoord, Fin.cons_zero, Fin.cons_succ]
          change 2*t*(a*v₀ + R) - 4*(|v₁-v₀| + T) - (z-v₀)^2 ≤
            2*t*R - 4*T - (ocClip (z+t*a)-v₁)^2 + (2*t*a*z+t^2)
          linarith only [H]
        _ ≤ _ := by
          rw [oc_add, oc_const]
          exact add_le_add I le_rfl
    rw [oc_split]
    have H₀ := side false
    have H₁ := side true
    simp only [bit, Bool.false_eq_true, if_false, if_true, Nat.cast_succ] at H₀ H₁ ⊢
    linarith only [H₀,H₁]

private theorem oc_back {n : ℕ} (i : Fin n) (x : Cube n) :
    flipAt i (flipAt i x) = x := by
  funext j
  by_cases h : j = i
  · subst j
    simp [flipAt]
  · simp [flipAt, h]

private theorem oc_neg {n : ℕ} (i : Fin n) (x : Cube n) :
    cubeCoord (flipAt i x) i = -cubeCoord x i := by
  cases h : x i <;> simp [cubeCoord, flipAt, h]

noncomputable def orderedEdgeLoss {n : ℕ} (f : Cube n → ℝ) (σ : Fin n → ℝ)
    (u : Cube n → Fin (n+1) → ℝ) (x : Cube n) (i : Fin n) : ℝ :=
  if f x = f (flipAt i x) then |u x i.castSucc - u (flipAt i x) i.castSucc| / 2
  else 1 - f x * (σ i * cubeCoord x i) * u x i.castSucc

private theorem oc_flux {n : ℕ} (f : Cube n → ℝ) (hf : ∀ x, |f x| = 1)
    (σ : Fin n → ℝ) (hσ : ∀ i, |σ i| = 1) (u : Cube n → Fin (n+1) → ℝ) :
    averageSensitivity f ≤ orderedCubeMean (fun x =>
      ∑ i, (f x * (σ i * cubeCoord x i) * u x i.castSucc + orderedEdgeLoss f σ u x i)) := by
  classical
  have edge (i : Fin n) : ((sensitiveVertices f i).card : ℝ) ≤
      ∑ x, (f x * (σ i * cubeCoord x i) * u x i.castSucc + orderedEdgeLoss f σ u x i) := by
    let D (x : Cube n) : ℝ := if f x ≠ f (flipAt i x) then 1 else 0
    let H (x : Cube n) :=
      f x * (σ i * cubeCoord x i) * u x i.castSucc + orderedEdgeLoss f σ u x i
    let e : Cube n ≃ Cube n := ⟨flipAt i, flipAt i, oc_back i, oc_back i⟩
    have hp (x : Cube n) : D x + D (flipAt i x) ≤ H x + H (flipAt i x) := by
      by_cases h : f (flipAt i x) = f x
      · have hb : |cubeCoord x i| = 1 := by cases hx : x i <;> simp [cubeCoord, hx]
        have hl := neg_abs_le ((f x * (σ i * cubeCoord x i)) *
          (u x i.castSucc - u (flipAt i x) i.castSucc))
        simp only [abs_mul, hf, hσ, hb, one_mul] at hl
        simp [D, H, orderedEdgeLoss, oc_back, oc_neg, h] <;>
          linarith only [hl, abs_sub_comm (u x i.castSucc) (u (flipAt i x) i.castSucc)]
      · simp [D, H, orderedEdgeLoss, oc_back, oc_neg, h, Ne.symm h] <;> linarith
    have hD : (∑ x, D (flipAt i x)) = ∑ x, D x := e.sum_comp D
    have hH : (∑ x, H (flipAt i x)) = ∑ x, H x := e.sum_comp H
    have ht := Finset.sum_le_sum (s := (Finset.univ : Finset (Cube n))) (fun x _ => hp x)
    simp only [Finset.sum_add_distrib, hD, hH] at ht
    have hc : (∑ x, D x) = ((sensitiveVertices f i).card : ℝ) := by
      dsimp only [D]
      rw [← Finset.sum_filter] <;> simp [sensitiveVertices]
    change _ ≤ ∑ x, H x
    linarith only [ht, hc]
  unfold averageSensitivity orderedCubeMean
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (Finset.sum_le_sum fun i _ => edge i).trans_eq Finset.sum_comm

theorem orderedSensitivityCertificate {n : ℕ} (f : Cube n → ℝ)
    (hf : ∀ x, |f x| = 1) (σ : Fin n → ℝ) (hσ : ∀ i, |σ i| = 1)
    (u : Cube n → Fin (n+1) → ℝ) (hu : ∀ x j, |u x j| ≤ 1)
    (t : ℝ) (ht : 0 < t) :
    2*t*averageSensitivity f ≤ 1 + (n : ℝ)*t^2 + orderedCubeMean (fun x =>
      4*(∑ i : Fin n, |u x i.succ - u x i.castSucc|) +
      2*t*(∑ i : Fin n, orderedEdgeLoss f σ u x i)) := by
  let v (x : Cube n) (j : Fin (n+1)) := f x * u x j
  have hv (x j) : |v x j| ≤ 1 := by simpa only [v, abs_mul, hf, one_mul] using hu x j
  let L (x : Cube n) := ∑ i : Fin n,
    (f x * (σ i * cubeCoord x i) * u x i.castSucc + orderedEdgeLoss f σ u x i)
  let K (x : Cube n) := 4*(∑ i : Fin n, |u x i.succ - u x i.castSucc|) +
    2*t*(∑ i : Fin n, orderedEdgeLoss f σ u x i)
  have hlocal (x : Cube n) : 2*t*L x - K x ≤ ocScore t 0 σ (v x) x + 1 := by
    have he (i : Fin n) : |v x i.succ - v x i.castSucc| =
        |u x i.succ - u x i.castSucc| := by
      simp only [v, ← mul_sub, abs_mul, hf, one_mul]
    have hs : (∑ i : Fin n, f x * (σ i * cubeCoord x i) * u x i.castSucc) =
        ∑ i : Fin n, (σ i * cubeCoord x i) * v x i.castSucc := by
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [v]
      ring
    have hb := pow_le_pow_left₀ (abs_nonneg _) (hv x 0) 2
    rw [sq_abs] at hb
    simp only [L, K, ocScore, Finset.sum_add_distrib, hs, he, zero_sub, neg_sq]
    linarith only [hb]
  have H := oc_mono hlocal
  rw [oc_sub (fun x => 2*t*L x) K, oc_mul (2*t) L,
    oc_add (fun x => ocScore t 0 σ (v x) x) (fun _ => 1),
    oc_const (n := n) 1] at H
  have G := oc_game t n 0 σ hσ v hv
  have I : averageSensitivity f ≤ orderedCubeMean L := oc_flux f hf σ hσ u
  change _ ≤ 1 + (n : ℝ)*t^2 + orderedCubeMean K
  linarith only [H, G, mul_le_mul_of_nonneg_left I (show 0 ≤ 2*t by positivity)]

private theorem oc_telescopes {n : ℕ} (v : Fin (n+1) → ℝ) :
    (∑ i : Fin n, (v i.succ - v i.castSucc)) = v (Fin.last n) - v 0 := by
  rw [Finset.sum_sub_distrib]
  linarith only [Fin.sum_univ_succ v, Fin.sum_univ_castSucc v]

theorem singleCrossingOrientationBound {n : ℕ} (hn : 0 < n) (f : Cube n → ℝ)
    (hf : ∀ x, |f x| = 1) (σ : Fin n → ℝ) (hσ : ∀ i, |σ i| = 1)
    (u : Cube n → Fin (n+1) → ℝ) (hu : ∀ x j, |u x j| ≤ 1)
    (horder : ∀ x, Monotone (u x) ∨ Antitone (u x)) :
    averageSensitivity f ≤ 3 * Real.sqrt (n : ℝ) +
      orderedCubeMean (fun x => ∑ i, orderedEdgeLoss f σ u x i) := by
  let s := Real.sqrt (n : ℝ)
  let t := 3/s
  have hs : 0 < s := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hs₂ : s^2 = (n : ℝ) := Real.sq_sqrt (by positivity)
  have ht : 0 < t := div_pos (by norm_num) hs
  have hts : t*s = 3 := div_mul_cancel₀ _ hs.ne'
  have hnt : (n : ℝ)*t^2 = 9 := by
    calc
      _ = (t*s)^2 := by rw [← hs₂]; ring
      _ = 9 := by rw [hts]; norm_num
  have hvar (x : Cube n) : (∑ i : Fin n, |u x i.succ - u x i.castSucc|) ≤ 2 := by
    have hi (i : Fin n) : i.castSucc ≤ i.succ := Nat.le_succ i.val
    have hL := abs_le.mp (hu x (Fin.last n))
    have h₀ := abs_le.mp (hu x 0)
    rcases horder x with hm | ha
    · simp_rw [abs_of_nonneg (sub_nonneg.mpr (hm (hi _)))]
      rw [oc_telescopes]
      linarith
    · calc
        _ = -(∑ i : Fin n, (u x i.succ - u x i.castSucc)) := by
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro i _
          exact abs_of_nonpos (sub_nonpos.mpr (ha (hi i)))
        _ ≤ 2 := by rw [oc_telescopes]; linarith
  let B (x : Cube n) := ∑ i, orderedEdgeLoss f σ u x i
  have herr := oc_mono (fun x : Cube n => show
    4*(∑ i : Fin n, |u x i.succ - u x i.castSucc|) + 2*t*B x ≤
    8 + 2*t*B x by linarith only [hvar x])
  rw [oc_add (fun _ => (8 : ℝ)) (fun x => 2*t*B x), oc_const, oc_mul (2*t) B] at herr
  have H := orderedSensitivityCertificate f hf σ hσ u hu t ht
  rw [hnt] at H
  change averageSensitivity f ≤ 3*s + orderedCubeMean B
  apply (mul_le_mul_iff_of_pos_left (show 0 < 2*t by positivity)).mp
  change orderedCubeMean (fun x => 4*(∑ i : Fin n, |u x i.succ - u x i.castSucc|) +
    2*t*(∑ i, orderedEdgeLoss f σ u x i)) ≤ 8 + 2*t*orderedCubeMean B at herr
  linarith only [H, herr, hts]

end
```
