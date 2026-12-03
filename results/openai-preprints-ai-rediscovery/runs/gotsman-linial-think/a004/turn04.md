```lean
set_option maxHeartbeats 1600000 in
theorem disjoint_threshold_window_reduction {m b n : ℕ}
    (e : Fin m × Fin b ≃ Fin n) (q : Fin m → Cube b → ℝ) (t : ℝ)
    (width c : Fin m → ℝ) (hw : ∀ j, 0 < width j) (hc : ∀ j, 0 ≤ c j)
    (hwindow : ∀ (j : Fin m) (u : ℝ),
      let r := fun x : Cube n =>
        t + ∑ l ∈ Finset.univ.erase j, q l (fun k => x (e (l,k)))
      (∑ x : Cube n, if u ≤ r x ∧ r x < u + width j then (1 : ℝ) else 0) /
        (2 : ℝ)^n ≤ c j) :
    ∃ F : Fin m → ℝ → ℝ,
      (∀ j, Monotone (F j)) ∧
      (∀ (j : Fin m) (u v : ℝ), u ≤ v →
        F j v - F j u ≤ c j * (1 + (v-u) / width j)) ∧
      averageSensitivity (fun x : Cube n =>
        thresholdSign (t + ∑ j : Fin m, q j (fun k => x (e (j,k))))) =
        ∑ j : Fin m, (∑ k : Fin b, ∑ z : Cube b,
          abs (F j (q j z) - F j (q j (flipAt k z)))) / (2 : ℝ)^b := by
  classical
  let N := (2 : ℝ)^n
  let M := (2 : ℝ)^b
  have hN : 0 < N := by dsimp [N]; positivity
  have hM : 0 < M := by dsimp [M]; positivity
  have cardM : (Fintype.card (Cube b) : ℝ) = M := by
    simp [Cube, M, Fintype.card_pi]
  let Z (x : Cube n) (j : Fin m) : Cube b := fun k => x (e (j,k))
  let r (j : Fin m) (x : Cube n) := t + ∑ l ∈ Finset.univ.erase j, q l (Z x l)
  let Q (x : Cube n) := t + ∑ l, q l (Z x l)
  let A (s : ℝ) : ℝ := if 0 ≤ s then 1 else 0
  let F (j : Fin m) (s : ℝ) := (∑ x : Cube n, A (r j x + s)) / N
  have Am : Monotone A := by
    intro u v huv
    dsimp only [A]
    split_ifs <;> linarith
  have Fm (j : Fin m) : Monotone (F j) := by
    intro u v huv
    exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun x _ => Am (add_le_add_left huv (r j x))) hN.le
  have step (j : Fin m) (s : ℝ) : F j (s + width j) - F j s ≤ c j := by
    have cross (x : Cube n) : A (r j x + (s + width j)) - A (r j x + s) =
        if -(s + width j) ≤ r j x ∧ r j x < -(s + width j) + width j
        then (1 : ℝ) else 0 := by
      have hl : -(s + width j) ≤ r j x ↔ 0 ≤ r j x + (s + width j) := by
        constructor <;> intro h <;> linarith only [h]
      have hr : r j x < -(s + width j) + width j ↔ r j x + s < 0 := by
        constructor <;> intro h <;> linarith only [h]
      rw [hl, hr]
      by_cases h : 0 ≤ r j x + s
      · have hp : 0 ≤ r j x + (s + width j) := by linarith only [h, hw j]
        simp [A, h, hp, not_lt.mpr h]
      · have hn := lt_of_not_ge h
        by_cases hp : 0 ≤ r j x + (s + width j) <;> simp [A, h, hn, hp]
    change (∑ x : Cube n, A (r j x + (s + width j))) / N -
      (∑ x : Cube n, A (r j x + s)) / N ≤ c j
    rw [← sub_div, ← Finset.sum_sub_distrib]
    simp only [cross]
    exact hwindow j (-(s + width j))
  have coarse (j : Fin m) (u v : ℝ) (huv : u ≤ v) :
      F j v - F j u ≤ c j * (1 + (v-u) / width j) := by
    have walk (k : ℕ) :
        F j (u + (k : ℝ)*width j) - F j u ≤ (k : ℝ)*c j := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.cast_succ, show u + ((k : ℝ)+1)*width j =
          (u + (k : ℝ)*width j) + width j by ring]
        linarith only [ih, step j (u + (k : ℝ)*width j)]
    have cover (k : ℕ) : v ≤ u + (k : ℝ)*width j →
        F j v - F j u ≤ c j * (1 + (v-u) / width j) := by
      induction k with
      | zero =>
        intro hv
        have he : u = v := le_antisymm huv (by simpa using hv)
        simpa only [← he, sub_self, zero_div, add_zero, mul_one] using hc j
      | succ k ih =>
        intro hv
        by_cases hk : v ≤ u + (k : ℝ)*width j
        · exact ih hk
        · have hlen : (k : ℝ) ≤ (v-u) / width j :=
            (le_div_iff₀ (hw j)).mpr (by linarith only [hk])
          have hlen' : ((k+1 : ℕ) : ℝ) ≤ 1 + (v-u) / width j := by
            rw [Nat.cast_succ]
            linarith only [hlen]
          linarith only [Fm j hv, walk (k+1), mul_le_mul_of_nonneg_right hlen' (hc j)]
    obtain ⟨k, hk⟩ := exists_nat_gt ((v-u) / width j)
    apply cover k
    linarith only [(div_lt_iff₀ (hw j)).mp hk]

  let put (j : Fin m) (x : Cube n) (z : Cube b) : Cube n := fun i =>
    if (e.symm i).1 = j then z (e.symm i).2 else x i
  have Zin (j : Fin m) (x : Cube n) (z : Cube b) : Z (put j x z) j = z := by
    funext k
    simp [Z, put]
  have Zout (j l : Fin m) (hl : l ≠ j) (x : Cube n) (z : Cube b) :
      Z (put j x z) l = Z x l := by
    funext k
    simp [Z, put, hl]
  have restPut (j : Fin m) (x : Cube n) (z : Cube b) :
      r j (put j x z) = r j x := by
    dsimp only [r]
    apply congrArg (fun v : ℝ => t + v)
    apply Finset.sum_congr rfl
    intro l hl
    rw [Zout j l (Finset.mem_erase.mp hl).1]
  have put2 (j : Fin m) (x : Cube n) (z : Cube b) :
      put j (put j x z) (Z x j) = x := by
    funext i
    obtain ⟨⟨l,k⟩, rfl⟩ := e.surjective i
    by_cases hl : l = j
    · subst l
      simp [put, Z]
    · simp [put, hl]
  let sw (j : Fin m) : Cube n × Cube b → Cube n × Cube b :=
    fun p => (put j p.1 p.2, Z p.1 j)
  have sw2 (j : Fin m) : Function.Involutive (sw j) := by
    rintro ⟨x,z⟩
    change (put j (put j x z) (Z x j), Z (put j x z) j) = (x,z)
    rw [put2, Zin]
  let E (j : Fin m) : Cube n × Cube b ≃ Cube n × Cube b :=
    ⟨sw j, sw j, sw2 j, sw2 j⟩
  have swapSum (j : Fin m) (g : Cube n → ℝ) :
      (∑ x : Cube n, ∑ z : Cube b, g (put j x z)) = M * ∑ x : Cube n, g x := by
    have H := (E j).sum_comp (fun p : Cube n × Cube b => g p.1)
    simp only [Fintype.sum_prod_type] at H
    change (∑ x : Cube n, ∑ z : Cube b, g (put j x z)) =
      (∑ x : Cube n, ∑ _z : Cube b, g x) at H
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, cardM,
      ← Finset.mul_sum] using H

  have splitQ (j : Fin m) (x : Cube n) : Q x = r j x + q j (Z x j) := by
    have h : (∑ l, q l (Z x l)) = q j (Z x j) +
        ∑ l ∈ Finset.univ.erase j, q l (Z x l) := by
      calc
        _ = ∑ l ∈ insert j (Finset.univ.erase j), q l (Z x l) := by
          rw [Finset.insert_erase (Finset.mem_univ j)]
        _ = _ := by simp
    dsimp only [Q, r]
    rw [h]
    ring
  have Zflip (j : Fin m) (k : Fin b) (x : Cube n) :
      Z (flipAt (e (j,k)) x) j = flipAt k (Z x j) := by
    funext s
    by_cases hs : s = k
    · subst s
      simp [Z, flipAt]
    · have h : e (j,s) ≠ e (j,k) := fun h => hs (congrArg Prod.snd (e.injective h))
      simp [Z, flipAt, h, hs]
  have restFlip (j : Fin m) (k : Fin b) (x : Cube n) :
      r j (flipAt (e (j,k)) x) = r j x := by
    dsimp only [r]
    apply congrArg (fun v : ℝ => t + v)
    apply Finset.sum_congr rfl
    intro l hl
    have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
    apply congrArg (q l)
    funext s
    have h : e (l,s) ≠ e (j,k) := fun h => hlj (congrArg Prod.fst (e.injective h))
    simp [Z, flipAt, h]
  have Qflip (j : Fin m) (k : Fin b) (x : Cube n) :
      Q (flipAt (e (j,k)) x) = r j x + q j (flipAt k (Z x j)) := by
    rw [splitQ j, restFlip, Zflip]

  have signedSum (j : Fin m) (u v : ℝ) :
      (∑ x : Cube n, (A (r j x + u) - A (r j x + v))) = N * (F j u - F j v) := by
    rw [Finset.sum_sub_distrib]
    dsimp only [F]
    field_simp [hN.ne'] <;> ring
  have collapse (j : Fin m) (u v : ℝ) :
      (∑ x : Cube n, abs (A (r j x + u) - A (r j x + v))) =
        N * abs (F j u - F j v) := by
    rcases le_total u v with h | h
    · have point (x : Cube n) : abs (A (r j x + u) - A (r j x + v)) =
          -(A (r j x + u) - A (r j x + v)) :=
        abs_of_nonpos (sub_nonpos.mpr (Am (add_le_add_left h _)))
      have eF : abs (F j u - F j v) = -(F j u - F j v) :=
        abs_of_nonpos (sub_nonpos.mpr (Fm j h))
      simp only [point, Finset.sum_neg_distrib, signedSum, eF] <;> ring
    · have point (x : Cube n) : abs (A (r j x + u) - A (r j x + v)) =
          A (r j x + u) - A (r j x + v) :=
        abs_of_nonneg (sub_nonneg.mpr (Am (add_le_add_left h _)))
      have eF : abs (F j u - F j v) = F j u - F j v :=
        abs_of_nonneg (sub_nonneg.mpr (Fm j h))
      simp only [point, signedSum, eF]

  let D (i : Fin n) (x : Cube n) := abs (A (Q x) - A (Q (flipAt i x)))
  have replacement (j : Fin m) (k : Fin b) (x : Cube n) (z : Cube b) :
      D (e (j,k)) (put j x z) =
        abs (A (r j x + q j z) - A (r j x + q j (flipAt k z))) := by
    dsimp only [D]
    rw [Qflip, splitQ j (put j x z), restPut, Zin]
  have direction (j : Fin m) (k : Fin b) :
      (∑ x : Cube n, D (e (j,k)) x) / N =
        (∑ z : Cube b, abs (F j (q j z) - F j (q j (flipAt k z)))) / M := by
    have H : M * (∑ x : Cube n, D (e (j,k)) x) =
        N * ∑ z : Cube b, abs (F j (q j z) - F j (q j (flipAt k z))) := by
      calc
        _ = ∑ x : Cube n, ∑ z : Cube b, D (e (j,k)) (put j x z) :=
          (swapSum j (D (e (j,k)))).symm
        _ = ∑ z : Cube b, ∑ x : Cube n,
              abs (A (r j x + q j z) - A (r j x + q j (flipAt k z))) := by
          simp_rw [replacement j k]
          rw [Finset.sum_comm]
        _ = _ := by simp only [collapse, Finset.mul_sum]
    apply (div_eq_div_iff hN.ne' hM.ne').mpr
    linarith only [H]
  have bit (u v : ℝ) :
      (if thresholdSign u ≠ thresholdSign v then (1 : ℝ) else 0) = abs (A u - A v) := by
    by_cases hu : 0 ≤ u <;> by_cases hv : 0 ≤ v <;>
      norm_num [A, thresholdSign, hu, hv]
  have count (i : Fin n) :
      ((sensitiveVertices (fun x => thresholdSign (Q x)) i).card : ℝ) = ∑ x, D i x := by
    calc
      _ = ∑ _x ∈ sensitiveVertices (fun x => thresholdSign (Q x)) i, (1 : ℝ) := by simp
      _ = ∑ x : Cube n, if thresholdSign (Q x) ≠ thresholdSign (Q (flipAt i x))
            then (1 : ℝ) else 0 := by
        simp only [sensitiveVertices, Finset.sum_filter]
      _ = _ := Finset.sum_congr rfl fun x _ => bit (Q x) (Q (flipAt i x))
  refine ⟨F, Fm, coarse, ?_⟩
  change (∑ i : Fin n, ((sensitiveVertices (fun x => thresholdSign (Q x)) i).card : ℝ) / N) = _
  simp only [count]
  rw [← e.sum_comp (fun i : Fin n => (∑ x : Cube n, D i x) / N), Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  change (∑ k : Fin b, (∑ x : Cube n, D (e (j,k)) x) / N) =
    (∑ k : Fin b, ∑ z : Cube b, abs (F j (q j z) - F j (q j (flipAt k z)))) / M
  simp_rw [direction j]
  simp only [div_eq_mul_inv, Finset.sum_mul]
```
