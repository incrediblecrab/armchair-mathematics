```lean
noncomputable def foldMean {n : ℕ} (f : Cube n → ℝ) : ℝ :=
  (∑ x, f x) / (2 : ℝ)^n

private theorem foldMean_mono {n : ℕ} {f g : Cube n → ℝ} (h : ∀ x, f x ≤ g x) :
    foldMean f ≤ foldMean g := by
  unfold foldMean
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (by positivity)

private theorem foldMean_nonneg {n : ℕ} {f : Cube n → ℝ} (h : ∀ x, 0 ≤ f x) :
    0 ≤ foldMean f := by
  unfold foldMean
  exact div_nonneg (Finset.sum_nonneg fun x _ => h x) (by positivity)

private theorem foldMean_aff {n : ℕ} (a b : ℝ) (g : Cube n → ℝ) :
    foldMean (fun x => a + b*g x) = a + b*foldMean g := by
  classical
  have hc : Fintype.card (Cube n) = 2^n := by simp [Cube, Fintype.card_pi]
  simp only [foldMean, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, hc, Nat.cast_pow, Nat.cast_ofNat, ← Finset.mul_sum]
  field_simp <;> ring

private theorem foldMean_cs {n : ℕ} (f g : Cube n → ℝ) :
    (foldMean (fun x => f x * g x))^2 ≤
      foldMean (fun x => (f x)^2) * foldMean (fun x => (g x)^2) := by
  classical
  have h : (∑ x, f x * g x)^2 ≤ (∑ x, (f x)^2) * ∑ x, (g x)^2 :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
  simpa only [foldMean, div_pow, div_mul_div_comm, ← sq] using
    div_le_div_of_nonneg_right h (show 0 ≤ ((2 : ℝ)^n)^2 by positivity)

private theorem foldFlip_twice {n : ℕ} (i : Fin n) (x : Cube n) :
    flipAt i (flipAt i x) = x := by
  funext j
  by_cases h : j = i
  · subst j
    simp [flipAt]
  · simp [flipAt, Function.update, h]

private def foldFlipPerm {n : ℕ} (i : Fin n) : Cube n ≃ Cube n :=
  ⟨flipAt i, flipAt i, foldFlip_twice i, foldFlip_twice i⟩

private theorem foldFlip_sign {n : ℕ} (i : Fin n) (x : Cube n) :
    cubeCoord (flipAt i x) i = -cubeCoord x i := by
  cases h : x i <;> simp [cubeCoord, flipAt, h]

private theorem fold_edge_pair {n : ℕ} (g : Cube n → ℝ) (c : ℝ)
    (hg : ∀ i x, x i = false → g x ≤ g (flipAt i x)) (i : Fin n) :
    foldMean (fun x => |g x - g (flipAt i x)|) =
      2 * foldMean (fun x => cubeCoord x i * (g x-c)) := by
  classical
  have edge (x : Cube n) : |g x - g (flipAt i x)| =
      cubeCoord x i * (g x-c) - cubeCoord x i * (g (flipAt i x)-c) := by
    cases h : x i with
    | false =>
      rw [abs_of_nonpos (sub_nonpos.mpr (hg i x h))]
      simp [cubeCoord, h] <;> ring
    | true =>
      have h' : (flipAt i x) i = false := by simp [flipAt, h]
      have hle := hg i (flipAt i x) h'
      rw [foldFlip_twice] at hle
      rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      simp [cubeCoord, h] <;> ring
  have hp := (foldFlipPerm i).sum_comp (fun x => cubeCoord x i * (g x-c))
  change (∑ x : Cube n, cubeCoord (flipAt i x) i * (g (flipAt i x)-c)) =
    ∑ x : Cube n, cubeCoord x i * (g x-c) at hp
  simp only [foldFlip_sign, neg_mul, Finset.sum_neg_distrib] at hp
  unfold foldMean
  simp_rw [edge]
  rw [Finset.sum_sub_distrib, ← hp]
  ring

private theorem fold_unate_square {n : ℕ} (g : Cube n → ℝ) (c : ℝ)
    (hg : ∀ i x, x i = false → g x ≤ g (flipAt i x)) :
    (∑ i : Fin n, foldMean (fun x => |g x - g (flipAt i x)|))^2 ≤
      4*(n : ℝ)*foldMean (fun x => (g x-c)^2) := by
  classical
  have flux : (∑ i : Fin n, foldMean (fun x => |g x - g (flipAt i x)|)) =
      2 * foldMean (fun x => (∑ i : Fin n, cubeCoord x i) * (g x-c)) := calc
    _ = ∑ i : Fin n, 2 * foldMean (fun x => cubeCoord x i * (g x-c)) :=
      Finset.sum_congr rfl fun i _ => fold_edge_pair g c hg i
    _ = _ := by
      rw [← Finset.mul_sum]
      apply congrArg (fun z : ℝ => 2*z)
      unfold foldMean
      rw [← Finset.sum_div, Finset.sum_comm]
      simp only [Finset.sum_mul]
  have w2 : foldMean (fun x : Cube n => (∑ i, cubeCoord x i)^2) = (n : ℝ) := by
    simpa [foldMean, blockMoment] using (block_even_moments n).1 (0 : ℝ)
  have hcs := foldMean_cs (fun x : Cube n => ∑ i, cubeCoord x i) (fun x => g x-c)
  rw [w2] at hcs
  rw [flux, mul_pow]
  linarith only [hcs]

private theorem fold_window_growth (F : ℝ → ℝ) (δ K : ℝ) (hδ : 0 < δ)
    (hK : 0 ≤ K) (hF : Monotone F) (hw : ∀ s, F (s+δ)-F s ≤ K) (a b : ℝ) :
    |F a-F b| ≤ K+(K/δ)*|a-b| := by
  have chain (r : ℝ) (k : ℕ) : F (r+(k : ℝ)*δ)-F r ≤ (k : ℝ)*K := by
    induction k with
    | zero => simp
    | succ k ih =>
      have step := hw (r+(k : ℝ)*δ)
      rw [Nat.cast_succ, show r+((k : ℝ)+1)*δ = (r+(k : ℝ)*δ)+δ by ring]
      linarith only [step, ih]
  have one (u v : ℝ) (h : v ≤ u) : F u-F v ≤ K+(K/δ)*(u-v) := by
    let k : ℕ := ⌊(u-v)/δ⌋₊
    have lo : (k : ℝ) ≤ (u-v)/δ :=
      Nat.floor_le (div_nonneg (sub_nonneg.mpr h) hδ.le)
    have hi : (u-v)/δ < (k : ℝ)+1 := Nat.lt_floor_add_one _
    have hu : u ≤ v+((k+1 : ℕ) : ℝ)*δ := by
      rw [Nat.cast_succ]
      linarith only [(div_lt_iff₀ hδ).mp hi]
    calc
      F u-F v ≤ ((k+1 : ℕ) : ℝ)*K := by linarith only [hF hu, chain v (k+1)]
      _ = K+(k : ℝ)*K := by rw [Nat.cast_succ]; ring
      _ ≤ K+((u-v)/δ)*K :=
        add_le_add (le_refl K) (mul_le_mul_of_nonneg_right lo hK)
      _ = _ := by ring
  rcases le_total b a with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr (hF h)), abs_of_nonneg (sub_nonneg.mpr h)]
    exact one a b h
  · rw [abs_sub_comm (F a) (F b), abs_sub_comm a b,
      abs_of_nonneg (sub_nonneg.mpr (hF h)), abs_of_nonneg (sub_nonneg.mpr h)]
    exact one b a h

-- A monotone lift of the folded response. Its increments dominate the
-- original increments even on edges that pass through the turning point.
private noncomputable def foldLift (F : ℝ → ℝ) (s : ℝ) : ℝ :=
  if 0 ≤ s then F (s^2)-F 0 else -(F (s^2)-F 0)

private theorem foldLift_mono (F : ℝ → ℝ) (hF : Monotone F) :
    Monotone (foldLift F) := by
  intro u v huv
  by_cases hu : 0 ≤ u
  · have hv := hu.trans huv
    simp only [foldLift, if_pos hu, if_pos hv]
    linarith only [hF (pow_le_pow_left₀ hu huv 2)]
  · by_cases hv : 0 ≤ v
    · simp only [foldLift, if_neg hu, if_pos hv]
      linarith only [hF (sq_nonneg u), hF (sq_nonneg v)]
    · have hsq : v^2 ≤ u^2 := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr huv) (show 0 ≤ -(u+v) by linarith)]
      simp only [foldLift, if_neg hu, if_neg hv]
      linarith only [hF hsq]

private theorem foldLift_dom (F : ℝ → ℝ) (hF : Monotone F) (u v : ℝ) :
    |F (u^2)-F (v^2)| ≤ |foldLift F u-foldLift F v| := by
  have mag (s : ℝ) : |foldLift F s| = F (s^2)-F 0 := by
    unfold foldLift
    split_ifs <;> simp only [abs_neg, abs_of_nonneg (sub_nonneg.mpr (hF (sq_nonneg s)))]
  have tri (a b : ℝ) : |a| ≤ |a-b|+|b| := by
    simpa only [sub_add_cancel] using abs_add_le (a-b) b
  have rev (a b : ℝ) : abs (|a|-|b|) ≤ |a-b| := by
    have h₁ := tri a b
    have h₂ := tri b a
    rw [abs_sub_comm b a] at h₂
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have e : (F (u^2)-F 0)-(F (v^2)-F 0) = F (u^2)-F (v^2) := by ring
  simpa only [mag, e] using rev (foldLift F u) (foldLift F v)

private theorem foldLift_increment (F : ℝ → ℝ) (K L : ℝ) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hF : Monotone F) (h : ∀ s t, |F s-F t| ≤ K+L*|s-t|) (A r : ℝ) :
    |foldLift F (A+r)-foldLift F A| ≤ 2*K+L*(|2*A*r|+r^2) := by
  have e : |(A+r)^2-A^2| ≤ |2*A*r|+r^2 := calc
    _ = |2*A*r+r^2| := congrArg abs (by ring)
    _ ≤ _ := by simpa only [abs_of_nonneg (sq_nonneg r)] using abs_add_le (2*A*r) (r^2)
  have same : |F ((A+r)^2)-F (A^2)| ≤ 2*K+L*(|2*A*r|+r^2) := by
    linarith only [h ((A+r)^2) (A^2), mul_le_mul_of_nonneg_left e hL, hK]
  have hp (s : ℝ) : F (s^2)-F 0 ≤ K+L*s^2 := by
    simpa only [sub_zero, abs_of_nonneg (sq_nonneg s),
      abs_of_nonneg (sub_nonneg.mpr (hF (sq_nonneg s)))] using h (s^2) 0
  have opp (ha : A*(A+r) ≤ 0) :
      (F ((A+r)^2)-F 0)+(F (A^2)-F 0) ≤ 2*K+L*(|2*A*r|+r^2) := by
    have es : (A+r)^2+A^2 ≤ |2*A*r|+r^2 := by
      nlinarith only [ha, abs_nonneg (2*A*r)]
    linarith only [hp (A+r), hp A, mul_le_mul_of_nonneg_left es hL]
  have sumAbs (s t : ℝ) : |(F (s^2)-F 0)+(F (t^2)-F 0)| =
      (F (s^2)-F 0)+(F (t^2)-F 0) :=
    abs_of_nonneg (add_nonneg (sub_nonneg.mpr (hF (sq_nonneg s)))
      (sub_nonneg.mpr (hF (sq_nonneg t))))
  have e₁ (x y z : ℝ) : (x-z)-(y-z) = x-y := by ring
  have e₂ (x y z : ℝ) : -(x-z) - -(y-z) = -(x-y) := by ring
  have e₃ (x y : ℝ) : -x-y = -(x+y) := by ring
  by_cases hu : 0 ≤ A+r
  · by_cases hv : 0 ≤ A
    · simpa only [foldLift, if_pos hu, if_pos hv, e₁] using same
    · simpa only [foldLift, if_pos hu, if_neg hv, sub_neg_eq_add, sumAbs] using
        opp (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hv) hu)
  · by_cases hv : 0 ≤ A
    · simpa only [foldLift, if_neg hu, if_pos hv, e₃, abs_neg, sumAbs] using
        opp (mul_nonpos_of_nonneg_of_nonpos hv (le_of_not_ge hu))
    · simpa only [foldLift, if_neg hu, if_neg hv, e₂, abs_neg] using same

-- A may be the conditioned contribution of the largest coefficient.
-- Centering the lift at A, not at zero, eliminates any A^4 term.
theorem folded_square_flux_from_window {n : ℕ} (R : Cube n → ℝ) (F : ℝ → ℝ)
    (A δ K : ℝ) (hδ : 0 < δ) (hK : 0 ≤ K) (hF : Monotone F)
    (hw : ∀ s, F (s+δ)-F s ≤ K)
    (hR : ∀ i x, x i = false → R x ≤ R (flipAt i x)) :
    (∑ i : Fin n, foldMean (fun x =>
      |F ((A+R x)^2) - F ((A+R (flipAt i x))^2)|))^2 ≤
    4*(n : ℝ)*(12*K^2 + 3*(K/δ)^2*foldMean (fun x => (2*A*R x)^2+(R x)^4)) := by
  classical
  let L := K/δ
  have hL : 0 ≤ L := div_nonneg hK hδ.le
  have inc := fold_window_growth F δ K hδ hK hF hw
  have cs3 (u v w : ℝ) : (u+v+w)^2 ≤ 3*(u^2+v^2+w^2) := by
    nlinarith only [sq_nonneg (u-v), sq_nonneg (v-w), sq_nonneg (w-u)]
  have sqbd (r : ℝ) : (foldLift F (A+r)-foldLift F A)^2 ≤
      12*K^2 + 3*L^2*((2*A*r)^2+r^4) := by
    have hs := foldLift_increment F K L hK hL hF inc A r
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hs 2
    rw [sq_abs] at hsq
    calc
      _ ≤ (2*K+L*(|2*A*r|+r^2))^2 := hsq
      _ = (2*K + L*|2*A*r| + L*r^2)^2 := by ring
      _ ≤ 3*((2*K)^2+(L*|2*A*r|)^2+(L*r^2)^2) := cs3 _ _ _
      _ = _ := by simp only [mul_pow, sq_abs]; ring
  let f : Cube n → ℝ := fun x => F ((A+R x)^2)
  let g : Cube n → ℝ := fun x => foldLift F (A+R x)
  let V (u : Cube n → ℝ) := ∑ i : Fin n, foldMean (fun x => |u x-u (flipAt i x)|)
  have hg (i : Fin n) (x : Cube n) (hx : x i = false) : g x ≤ g (flipAt i x) :=
    foldLift_mono F hF (add_le_add (le_refl A) (hR i x hx))
  have hcmp : V f ≤ V g := by
    apply Finset.sum_le_sum
    intro i _
    exact foldMean_mono (fun x => foldLift_dom F hF (A+R x) (A+R (flipAt i x)))
  have hnon : 0 ≤ V f := Finset.sum_nonneg fun i _ =>
    foldMean_nonneg (f := fun x => |f x-f (flipAt i x)|) (fun x => abs_nonneg _)
  have hball : foldMean (fun x => (g x-foldLift F A)^2) ≤
      12*K^2 + 3*L^2*foldMean (fun x => (2*A*R x)^2+(R x)^4) := calc
    _ ≤ foldMean (fun x => 12*K^2 + 3*L^2*((2*A*R x)^2+(R x)^4)) :=
      foldMean_mono (fun x => sqbd (R x))
    _ = _ := foldMean_aff _ _ _
  calc
    (V f)^2 ≤ (V g)^2 := pow_le_pow_left₀ hnon hcmp 2
    _ ≤ 4*(n : ℝ)*foldMean (fun x => (g x-foldLift F A)^2) :=
      fold_unate_square g (foldLift F A) hg
    _ ≤ _ := mul_le_mul_of_nonneg_left hball (by positivity)
```
