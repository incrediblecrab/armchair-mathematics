```lean
private theorem escape_ladder_estimate (n : ℕ) (q d : ℝ) (hq : 2 ≤ q) (hd : 0 ≤ d)
    (h v : ℕ → ℝ) (hh : ∀ j, 0 < h j) (step : ∀ j, h (j+1) = q * h j)
    (osc : ∀ j < n, |v j| ≤ h j) (smooth : ∀ j < n, |v j| ≤ d^2 / h j) :
    |∑ j ∈ Finset.range n, v j| ≤ 4*d ∧
      ∀ i < n, |(∑ j ∈ Finset.range n, v j) - v i| ≤
        (h i + d^2 / h i) / (q-1) := by
  let A (m : ℕ) := ∑ j ∈ Finset.range m, v j
  have addA (m : ℕ) : A (m+1) = A m + v m := Finset.sum_range_succ ..
  have hq' : 0 < q-1 := by linarith
  have hq0 : 0 < q := by linarith
  have hq2 : 0 ≤ q-2 := by linarith
  have prefix (m : ℕ) (hm : m ≤ n) : |A m| ≤ h m / (q-1) := by
    induction m with
    | zero => simpa [A] using div_nonneg (hh 0).le hq'.le
    | succ m ih =>
      have hm' : m < n := by omega
      rw [addA]
      calc
        _ ≤ |A m| + |v m| := abs_add_le ..
        _ ≤ h m / (q-1) + h m := add_le_add (ih hm'.le) (osc m hm')
        _ = h (m+1) / (q-1) := by
          rw [step m]
          field_simp [ne_of_gt hq'] <;> ring
  have tail (k j : ℕ) (hkj : j+k ≤ n) :
      |A (j+k) - A j| ≤ q * (d^2 / h j) / (q-1) := by
    induction k generalizing j with
    | zero =>
      simp only [Nat.add_zero, sub_self, abs_zero]
      exact div_nonneg (mul_nonneg hq0.le (div_nonneg (sq_nonneg d) (hh j).le)) hq'.le
    | succ k ih =>
      have hj : j < n := by omega
      have T := ih (j+1) (by omega)
      have he : A (j+(k+1)) - A j = (A (j+1+k) - A (j+1)) + v j := by
        rw [show j+(k+1) = j+1+k by omega, addA j]
        ring
      rw [he]
      calc
        _ ≤ |A (j+1+k) - A (j+1)| + |v j| := abs_add_le ..
        _ ≤ q * (d^2 / h (j+1)) / (q-1) + d^2 / h j := add_le_add T (smooth j hj)
        _ = _ := by
          rw [step j]
          field_simp [ne_of_gt hq', ne_of_gt hq0, ne_of_gt (hh j)] <;> ring
  change |A n| ≤ 4*d ∧ ∀ i < n, |A n - v i| ≤ (h i + d^2 / h i) / (q-1)
  constructor
  · have splitAt (m : ℕ) (hm : m ≤ n) :
        ∃ j ≤ m, |A j| ≤ 2*d ∧ (j = m ∨ d ≤ h j) := by
      induction m with
      | zero =>
        exact ⟨0, le_rfl, by simpa [A] using (show 0 ≤ 2*d by linarith), Or.inl rfl⟩
      | succ m ih =>
        obtain ⟨j, hj, hA, hj'⟩ := ih (by omega)
        by_cases H : d ≤ h j
        · exact ⟨j, by omega, hA, Or.inr H⟩
        · have he := hj'.resolve_right H
          subst j
          have hm' : m < n := by omega
          have hp : |A m| ≤ h m := (prefix m hm'.le).trans
            ((div_le_iff₀ hq').mpr (by nlinarith only [mul_nonneg (hh m).le hq2]))
          refine ⟨m+1, le_rfl, ?_, Or.inl rfl⟩
          rw [addA]
          linarith only [abs_add_le (A m) (v m), hp, osc m hm', lt_of_not_ge H]
    obtain ⟨j, hj, hA, he | hbig⟩ := splitAt n le_rfl
    · subst j
      linarith only [hA, hd]
    · have T := tail (n-j) j (by omega)
      rw [show j+(n-j) = n by omega] at T
      have hratio : d^2 / h j ≤ d :=
        (div_le_iff₀ (hh j)).mpr (by nlinarith only [mul_le_mul_of_nonneg_left hbig hd])
      have hcost : q * (d^2 / h j) / (q-1) ≤ 2*d := by
        apply (div_le_iff₀ hq').mpr
        calc
          _ ≤ q*d := mul_le_mul_of_nonneg_left hratio hq0.le
          _ ≤ _ := by nlinarith only [mul_nonneg hd hq2]
      calc
        |A n| = |(A n - A j) + A j| := by rw [sub_add_cancel]
        _ ≤ |A n - A j| + |A j| := abs_add_le ..
        _ ≤ 4*d := by linarith only [T, hcost, hA]
  · intro i hi
    have T := tail (n-(i+1)) (i+1) (by omega)
    rw [show i+1+(n-(i+1)) = n by omega] at T
    have T' : |A n - A (i+1)| ≤ (d^2 / h i) / (q-1) := by
      calc
        _ ≤ q * (d^2 / h (i+1)) / (q-1) := T
        _ = _ := by
          rw [step i]
          field_simp [ne_of_gt hq', ne_of_gt hq0, ne_of_gt (hh i)] <;> ring
    calc
      |A n - v i| = |(A n - A (i+1)) + A i| := by rw [addA i]; ring_nf
      _ ≤ |A n - A (i+1)| + |A i| := abs_add_le ..
      _ ≤ (d^2 / h i) / (q-1) + h i / (q-1) := add_le_add T' (prefix i hi.le)
      _ = _ := by ring

/-- Reusing each color in `p+1` scale classes gives simultaneous signed-increment
control, not merely detection in expectation. On the annulus `4*r i ≤ d ≤ 8*r i`
the additive error is at most `65*r i / (2^(p+1)-1)`, independently of depth. -/
theorem quadratic_dyadic_detector_chart {X C : Type*} [PseudoMetricSpace X]
    (p n : ℕ) (r : ℕ → ℝ) (hr : ∀ i, 0 < r i) (step : ∀ i, r (i+1) = 2*r i)
    (G : ℕ → C → X → ℝ)
    (osc : ∀ i c x y, |G i c x - G i c y| ≤ r i)
    (smooth : ∀ i c x y, |G i c x - G i c y| ≤ dist x y ^ 2 / r i) :
    ∃ F : Fin (p+1) → C → X → ℝ,
      (∀ a c x y, |F a c x - F a c y| ≤ 4 * dist x y) ∧
      ∀ i < n*(p+1), ∃ a, ∀ c x y,
        |(F a c x - F a c y) - (G i c x - G i c y)| ≤
          (r i + dist x y ^ 2 / r i) / ((2:ℝ)^(p+1)-1) := by
  let idx (a : Fin (p+1)) (j : ℕ) := a.val + (p+1)*j
  let F (a : Fin (p+1)) (c : C) (x : X) :=
    ∑ j ∈ Finset.range n, G (idx a j) c x
  have one (k : ℕ) : (1:ℝ) ≤ 2^k := by
    induction k with
    | zero => norm_num
    | succ k ih => rw [pow_succ]; linarith
  have hq : (2:ℝ) ≤ 2^(p+1) := by rw [pow_succ]; linarith only [one p]
  have iter (u k : ℕ) : r (u+k) = (2:ℝ)^k * r u := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.add_succ, step, ih, pow_succ]; ring
  have ladder (a : Fin (p+1)) (j : ℕ) :
      r (idx a (j+1)) = (2:ℝ)^(p+1) * r (idx a j) := by
    have he : idx a (j+1) = idx a j + (p+1) := by
      simp only [idx, Nat.mul_succ, Nat.add_assoc]
    rw [he, iter]
  have bounds (a : Fin (p+1)) (c : C) (x y : X) :
      |F a c x - F a c y| ≤ 4 * dist x y ∧
      ∀ j < n, |(F a c x - F a c y) - (G (idx a j) c x - G (idx a j) c y)| ≤
        (r (idx a j) + dist x y ^ 2 / r (idx a j)) / ((2:ℝ)^(p+1)-1) := by
    have H := escape_ladder_estimate n _ (dist x y) hq dist_nonneg
      (fun j => r (idx a j)) (fun j => G (idx a j) c x - G (idx a j) c y)
      (fun j => hr _) (ladder a) (fun j _ => osc _ c x y) (fun j _ => smooth _ c x y)
    simpa only [F, Finset.sum_sub_distrib] using H
  refine ⟨F, fun a c x y => (bounds a c x y).1, ?_⟩
  intro i hi
  let a : Fin (p+1) := ⟨i%(p+1), Nat.mod_lt _ (Nat.succ_pos p)⟩
  have hj : i/(p+1) < n := (Nat.div_lt_iff_lt_mul (Nat.succ_pos p)).mpr hi
  have he : idx a (i/(p+1)) = i := Nat.mod_add_div i (p+1)
  refine ⟨a, fun c x y => ?_⟩
  have H := (bounds a c x y).2 _ hj
  rwa [he] at H
```
