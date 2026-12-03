```lean
set_option maxHeartbeats 2400000 in
theorem weighted_square_flux_of_window {n : ℕ} (j : Fin n) (a : Fin n → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hmax : ∀ i, a i ≤ a j)
    (hvar : 2 * ((∑ i, (a i)^2)^2 - ∑ i, (a i)^4) ≤ 1)
    (F : ℝ → ℝ) (hF : Monotone F) (K : ℝ) (hK : 0 ≤ K)
    (hwin : ∀ u v : ℝ, u ≤ v → F v - F u ≤ K * (1 + v - u)) :
    let f := fun x : Cube n => F ((∑ i, a i * cubeCoord x i)^2)
    (∑ i : Fin n, ∑ x : Cube n, |f x - f (flipAt i x)|) / (2 : ℝ)^n ≤
      12 * K * Real.sqrt (n : ℝ) := by
  classical
  let N := (2 : ℝ)^n
  have hN : 0 < N := by dsimp [N]; positivity
  have hcard : (Fintype.card (Cube n) : ℝ) = N := by
    simp [Cube, N, Fintype.card_pi]
  have inv (i : Fin n) (x : Cube n) : flipAt i (flipAt i x) = x := by
    funext k
    by_cases h : k = i
    · subst k
      simp [flipAt]
    · simp [flipAt, h]
  have perm (i : Fin n) (g : Cube n → ℝ) :
      (∑ x, g (flipAt i x)) = ∑ x, g x :=
    (show Cube n ≃ Cube n from ⟨flipAt i, flipAt i, inv i, inv i⟩).sum_comp g
  have negc (i : Fin n) (x : Cube n) :
      cubeCoord (flipAt i x) i = -cubeCoord x i := by
    cases h : x i <;> simp [cubeCoord, flipAt, h]
  have other (i k : Fin n) (hk : k ≠ i) (x : Cube n) :
      cubeCoord (flipAt i x) k = cubeCoord x k := by simp [cubeCoord, flipAt, hk]
  have paired (i : Fin n) (g h : Cube n → ℝ)
      (hp : ∀ x, g x + g (flipAt i x) = 2 * h x) :
      (∑ x, g x) = ∑ x, h x := by
    have H : (∑ x : Cube n, (g x + g (flipAt i x))) =
        ∑ x : Cube n, 2 * h x :=
      Finset.sum_congr rfl fun x _ => hp x
    rw [Finset.sum_add_distrib, perm i g, ← Finset.mul_sum] at H
    linarith only [H]
  let L (v : Fin n → ℝ) (s : Finset (Fin n)) (x : Cube n) :=
    ∑ i ∈ s, v i * cubeCoord x i
  have fixed (v : Fin n → ℝ) (s : Finset (Fin n)) (i : Fin n) (hi : i ∉ s)
      (x : Cube n) : L v s (flipAt i x) = L v s x := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [other i k (fun e => hi (e ▸ hk))]
  have moments (v : Fin n → ℝ) (s : Finset (Fin n)) :
      (∑ x, (L v s x)^2) = N * (∑ i ∈ s, (v i)^2) ∧
      (∑ x, (L v s x)^4) ≤ N * (3 * (∑ i ∈ s, (v i)^2)^2) := by
    induction s using Finset.induction_on with
    | empty => simp [L]
    | @insert i s hi ih =>
      have ins (x) : L v (insert i s) x = v i * cubeCoord x i + L v s x := by
        simp [L, hi]
      have p (x : Cube n) :
          (L v (insert i s) x)^2 + (L v (insert i s) (flipAt i x))^2 =
            2 * ((L v s x)^2 + (v i)^2) ∧
          (L v (insert i s) x)^4 + (L v (insert i s) (flipAt i x))^4 =
            2 * ((L v s x)^4 + 6*(v i)^2*(L v s x)^2 + (v i)^4) := by
        constructor <;> simp only [ins, fixed v s i hi, negc] <;>
          cases hx : x i <;> simp [cubeCoord, hx] <;> ring
      have h₂ := paired i (fun x => (L v (insert i s) x)^2) _ (fun x => (p x).1)
      have h₄ := paired i (fun x => (L v (insert i s) x)^4) _ (fun x => (p x).2)
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, hcard, ih.1] at h₂ h₄
      simp only [Finset.sum_insert hi]
      constructor
      · linarith only [h₂]
      · linarith only [h₄, ih.2, show 0 ≤ N * (v i)^4 by positivity]
  have splitAt (i : Fin n) (v : Fin n → ℝ) :
      (∑ k, v k) = v i + ∑ k ∈ Finset.univ.erase i, v k := by
    calc
      _ = ∑ k ∈ insert i (Finset.univ.erase i), v k := by
        rw [Finset.insert_erase (Finset.mem_univ i)]
      _ = _ := by simp
  let s := Finset.univ.erase j
  let V := ∑ i ∈ s, (a i)^2
  let R := L a s
  let b := fun x : Cube n => a j * cubeCoord x j
  let T := fun x : Cube n => ∑ i, a i * cubeCoord x i
  have hT (x : Cube n) : T x = b x + R x := splitAt j _
  have hW : (∑ i ∈ s, (a i)^4) ≤ (a j)^2 * V := by
    dsimp only [V]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    linarith only [mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (ha i) (hmax i) 2) (sq_nonneg (a i))]
  have hvar' : 2 * (((a j)^2 + V)^2 - ((a j)^4 + ∑ i ∈ s, (a i)^4)) ≤ 1 := by
    rw [splitAt j (fun i => (a i)^2), splitAt j (fun i => (a i)^4)] at hvar
    exact hvar
  have budget : 4*(a j)^2*V + 3*V^2 ≤ 2 := by
    linarith only [hvar', hW, sq_nonneg V]
  have hR₂ : (∑ x, (R x)^2) = N*V := (moments a s).1
  have hR₄ : (∑ x, (R x)^4) ≤ N*(3*V^2) := (moments a s).2

  let G := fun u : ℝ => if 0 ≤ u then F (u^2) - F 0 else -(F (u^2) - F 0)
  have mono : Monotone G := by
    intro u v huv
    by_cases hu : 0 ≤ u
    · simp only [G, if_pos hu, if_pos (hu.trans huv)]
      exact sub_le_sub_right (hF (pow_le_pow_left₀ hu huv 2)) _
    · by_cases hv : 0 ≤ v
      · simp only [G, if_neg hu, if_pos hv]
        linarith only [hF (sq_nonneg u), hF (sq_nonneg v)]
      · simp only [G, if_neg hu, if_neg hv]
        have hs : v^2 ≤ u^2 := by
          nlinarith only [mul_nonneg (sub_nonneg.mpr huv) (show 0 ≤ -u-v by linarith)]
        linarith only [hF hs]
  have absG (u : ℝ) : |G u| = F (u^2) - F 0 := by
    have hd : 0 ≤ F (u^2) - F 0 := sub_nonneg.mpr (hF (sq_nonneg u))
    by_cases hu : 0 ≤ u
    · simp only [G, if_pos hu, abs_of_nonneg hd]
    · simp only [G, if_neg hu, abs_neg, abs_of_nonneg hd]
  have contract (u v : ℝ) : |F (u^2) - F (v^2)| ≤ |G u - G v| := by
    calc
      _ = abs (abs (G u) - abs (G v)) := by
        simp only [absG]
        congr 1 <;> ring
      _ ≤ _ := abs_abs_sub_abs_le_abs_sub _ _
  have winabs (u v : ℝ) : |F u - F v| ≤ K*(1 + |u-v|) := by
    rcases le_total u v with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr (hF h)), abs_of_nonpos (sub_nonpos.mpr h)]
      linarith only [hwin u v h]
    · rw [abs_of_nonneg (sub_nonneg.mpr (hF h)), abs_of_nonneg (sub_nonneg.mpr h)]
      linarith only [hwin v u h]
  have shift (u r : ℝ) : |G (u+r) - G u| ≤ K*(2 + |2*u*r| + r^2) := by
    have hs : |(u+r)^2-u^2| ≤ |2*u*r| + r^2 := by
      have hr : abs (r^2) = r^2 := abs_of_nonneg (show (0 : ℝ) ≤ r^2 by positivity)
      calc
        _ = |2*u*r + r^2| := by rw [show (u+r)^2-u^2 = 2*u*r + r^2 by ring]
        _ ≤ abs (2*u*r) + abs (r^2) := abs_add_le _ _
        _ = _ := congrArg (fun z : ℝ => abs (2*u*r) + z) hr
    have same : |F ((u+r)^2) - F (u^2)| ≤ K*(2 + |2*u*r| + r^2) :=
      (winabs _ _).trans (mul_le_mul_of_nonneg_left (by linarith only [hs]) hK)
    have opp (hm : (u+r)*u ≤ 0) : |G (u+r) - G u| ≤ K*(2 + |2*u*r| + r^2) := by
      have ht := abs_add_le (G (u+r)) (-G u)
      simp only [← sub_eq_add_neg, abs_neg, absG] at ht
      have he : (1+(u+r)^2) + (1+u^2) ≤ 2 + |2*u*r| + r^2 := by
        linarith only [hm, abs_nonneg (2*u*r)]
      linarith only [ht, hwin 0 ((u+r)^2) (sq_nonneg _), hwin 0 (u^2) (sq_nonneg _),
        mul_le_mul_of_nonneg_left he hK]
    by_cases h : 0 ≤ u+r
    · by_cases k : 0 ≤ u
      · rw [show G (u+r) - G u = F ((u+r)^2) - F (u^2) by
              simp only [G, if_pos h, if_pos k]; ring]
        exact same
      · exact opp (mul_nonpos_of_nonneg_of_nonpos h (le_of_lt (lt_of_not_ge k)))
    · by_cases k : 0 ≤ u
      · exact opp (mul_nonpos_of_nonpos_of_nonneg (le_of_lt (lt_of_not_ge h)) k)
      · rw [show G (u+r) - G u = -(F ((u+r)^2) - F (u^2)) by
              simp only [G, if_neg h, if_neg k]; ring, abs_neg]
        exact same

  let w := fun x : Cube n => G (T x) - G (b x)
  let U := fun x : Cube n => 2 + |2*a j*R x| + (R x)^2
  have wbd (x : Cube n) : |w x| ≤ K * U x := by
    have hb : |2*b x*R x| = |2*a j*R x| := by
      cases h : x j <;> simp [b, cubeCoord, h, abs_mul]
    simpa only [w, U, hT, hb] using shift (b x) (R x)
  have u₂ (x : Cube n) : (U x)^2 ≤ 12 + 3*((2*a j*R x)^2 + (R x)^4) := by
    dsimp only [U]
    nlinarith only [sq_nonneg (2 - |2*a j*R x|), sq_nonneg (2 - (R x)^2),
      sq_nonneg (|2*a j*R x| - (R x)^2), sq_abs (2*a j*R x)]
  have hU : (∑ x, (U x)^2) ≤ 18*N := by
    have H := Finset.sum_le_sum (s := (Finset.univ : Finset (Cube n))) (fun x _ => u₂ x)
    have he (x : Cube n) : (2*a j*R x)^2 = (4*(a j)^2)*(R x)^2 := by ring
    simp only [he, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, hcard, hR₂] at H
    linarith only [H, hR₄, mul_le_mul_of_nonneg_left budget hN.le]

  let S := L (fun _ => 1) s
  let t := Real.sqrt (n : ℝ)
  have ht₂ : t^2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hn : 0 < n := by have := j.isLt; omega
  have ht : 0 < t := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hS : (∑ x, (S x)^2) = N * (s.card : ℝ) := by
    simpa only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] using
      (moments (fun _ => 1) s).1
  have hB : (∑ x, (1 + |S x|)^2) ≤ 2*N*t^2 := by
    have hi : insert j s = Finset.univ := Finset.insert_erase (Finset.mem_univ j)
    have hc : s.card+1 = n := by
      simpa [show j ∉ s by simp [s]] using congrArg Finset.card hi
    have hc' : (s.card : ℝ)+1 = (n : ℝ) := by exact_mod_cast hc
    have point (x : Cube n) : (1 + |S x|)^2 ≤ 2+2*(S x)^2 := by
      nlinarith only [sq_nonneg (1 - |S x|), sq_abs (S x)]
    have H := Finset.sum_le_sum (s := (Finset.univ : Finset (Cube n))) (fun x _ => point x)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, hcard, hS] at H
    rw [ht₂]
    linarith only [H, congrArg (fun z : ℝ => N*z) hc']
  have prodBd : (∑ x, U x * (1 + |S x|)) ≤ 6*t*N := by
    have point (x : Cube n) : (6*t)*(U x*(1 + |S x|)) ≤
        t^2*(U x)^2 + 9*(1 + |S x|)^2 := by
      linarith only [sq_nonneg (t*U x - 3*(1 + |S x|))]
    have H := Finset.sum_le_sum (s := (Finset.univ : Finset (Cube n))) (fun x _ => point x)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at H
    apply (mul_le_mul_iff_of_pos_left (show 0 < 6*t by positivity)).mp
    linarith only [H, hB, mul_le_mul_of_nonneg_left hU (sq_nonneg t)]

  let f := fun x : Cube n => F ((T x)^2)
  have leaf (i : Fin n) (hi : i ∈ s) (x : Cube n) :
      |f x - f (flipAt i x)| ≤ cubeCoord x i * (w x - w (flipAt i x)) := by
    have hij : i ≠ j := (Finset.mem_erase.mp hi).1
    have hb : b (flipAt i x) = b x := by simp only [b, other i j hij.symm]
    have lin (y : Cube n) :
        T y = a i*cubeCoord y i + L a (Finset.univ.erase i) y := splitAt i _
    have hd : T x - T (flipAt i x) = 2*a i*cubeCoord x i := by
      rw [lin x, lin (flipAt i x), negc, fixed a (Finset.univ.erase i) i (by simp)]
      ring
    rw [show w x - w (flipAt i x) = G (T x) - G (T (flipAt i x)) by
          simp only [w, hb]; ring]
    apply (contract (T x) (T (flipAt i x))).trans
    cases hx : x i with
    | false =>
      have he : cubeCoord x i = -1 := by simp [cubeCoord, hx]
      rw [he] at hd ⊢
      have hh : T x ≤ T (flipAt i x) := by linarith only [hd, ha i]
      simp only [abs_of_nonpos (sub_nonpos.mpr (mono hh)), neg_one_mul, le_refl]
    | true =>
      have he : cubeCoord x i = 1 := by simp [cubeCoord, hx]
      rw [he] at hd ⊢
      have hh : T (flipAt i x) ≤ T x := by linarith only [hd, ha i]
      simp only [abs_of_nonneg (sub_nonneg.mpr (mono hh)), one_mul, le_refl]
  have leaves : (∑ i ∈ s, ∑ x, |f x - f (flipAt i x)|) ≤ 2*∑ x, w x*S x := by
    calc
      _ ≤ ∑ i ∈ s, 2*∑ x, cubeCoord x i*w x := by
        apply Finset.sum_le_sum
        intro i hi
        have H := Finset.sum_le_sum (s := (Finset.univ : Finset (Cube n)))
          (fun x _ => leaf i hi x)
        have E := perm i (fun x => cubeCoord x i * w (flipAt i x))
        simp only [negc, inv, neg_mul, Finset.sum_neg_distrib] at E
        simp only [mul_sub, Finset.sum_sub_distrib] at H
        linarith only [E, H]
      _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        apply Finset.sum_congr rfl
        intro x _
        simp only [S, L, one_mul, ← Finset.sum_mul]
        ring
  have root (x : Cube n) : |f x - F ((a j)^2)| ≤ |w x| := by
    have hb : (b x)^2 = (a j)^2 := by cases h : x j <;> simp [b, cubeCoord, h]
    simpa only [f, w, hb] using contract (T x) (b x)
  have rootSum : (∑ x, |f x - f (flipAt j x)|) ≤ 2 * ∑ x, |w x| := by
    have point (x : Cube n) : |f x - f (flipAt j x)| ≤ |w x| + |w (flipAt j x)| := by
      apply (abs_sub_le (f x) (F ((a j)^2)) (f (flipAt j x))).trans
      rw [abs_sub_comm (F ((a j)^2)) (f (flipAt j x))]
      exact add_le_add (root x) (root _)
    have H := Finset.sum_le_sum (s := (Finset.univ : Finset (Cube n))) (fun x _ => point x)
    rw [Finset.sum_add_distrib, perm j (fun x => |w x|)] at H
    linarith only [H]
  have point (x : Cube n) : abs (w x) + w x*S x ≤ K*(U x*(1 + abs (S x))) := by
    calc
      abs (w x) + w x*S x ≤ abs (w x) + abs (w x*S x) :=
        add_le_add (le_refl (abs (w x))) (le_abs_self (w x*S x))
      _ = abs (w x) * (1 + abs (S x)) := by rw [abs_mul]; ring
      _ ≤ K*(U x*(1 + abs (S x))) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (wbd x) (by positivity)
  have H := Finset.sum_le_sum (s := (Finset.univ : Finset (Cube n))) (fun x _ => point x)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at H
  change (∑ i : Fin n, ∑ x, |f x - f (flipAt i x)|)/N ≤ 12*K*t
  apply (div_le_iff₀ hN).mpr
  rw [splitAt j (fun i => ∑ x, |f x - f (flipAt i x)|)]
  change (∑ x, |f x - f (flipAt j x)|) + (∑ i ∈ s, ∑ x, |f x - f (flipAt i x)|) ≤ _
  linarith only [rootSum, leaves, H, mul_le_mul_of_nonneg_left prodBd hK]
```
