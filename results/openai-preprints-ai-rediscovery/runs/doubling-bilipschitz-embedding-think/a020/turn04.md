```lean
theorem lacunary_band_coordinate_reuse
    {X I : Type*} [PseudoMetricSpace X] (n m : ℕ)
    (r R : ℕ → ℝ) (hr : ∀ j, 0 < r j) (hband : ∀ j, r j ≤ R j)
    (hstep : ∀ j, 2 * R j ≤ r (j + 1))
    (L : ℝ) (hL : 0 ≤ L) (hpalette : 4 * L ≤ (2 : ℝ)^m)
    (g : ℕ → I → X → ℝ)
    (flat : ∀ j < n, ∀ i (x y : X), dist x y < r j → g j i x = g j i y)
    (cap : ∀ j < n, ∀ i (x y : X),
      |g j i x - g j i y| ≤ L * min (R j) (dist x y))
    (detect : ∀ j < n, ∀ x y : X, r j ≤ dist x y → dist x y ≤ R j →
      ∃ i, dist x y / 2 ≤ |g j i x - g j i y|) :
    ∃ F : Fin (m + 1) → I → X → ℝ,
      (∀ c i x y, |F c i x - F c i y| ≤ 2 * L * dist x y) ∧
      ∀ j < n, ∀ x y : X, r j ≤ dist x y → dist x y ≤ R j →
        ∃ c i, dist x y / 4 ≤ |F c i x - F c i y| := by
  classical
  let col (j : ℕ) : Fin (m + 1) := ⟨j % (m + 1), Nat.mod_lt _ (by omega)⟩
  have spacing {a b : ℕ} (hab : a < b) (he : col a = col b) :
      a + (m + 1) ≤ b := by
    have e : a % (m + 1) = b % (m + 1) := congrArg Fin.val he
    have A := Nat.mod_add_div a (m + 1)
    have B := Nat.mod_add_div b (m + 1)
    have hq : a / (m + 1) < b / (m + 1) := by
      by_contra! h
      have H := Nat.mul_le_mul_left (m + 1) h
      omega
    have H := Nat.mul_le_mul_left (m + 1)
      (show a / (m + 1) + 1 ≤ b / (m + 1) from hq)
    rw [Nat.mul_add, Nat.mul_one] at H
    omega
  let u (j : ℕ) (c : Fin (m + 1)) (i : I) (x : X) :=
    if col j = c then g j i x else 0
  let S (t : ℕ) (c : Fin (m + 1)) (i : I) (x : X) :=
    ∑ j ∈ Finset.range t, u j c i x
  let δ (t : ℕ) (c : Fin (m + 1)) (i : I) (x y : X) :=
    S t c i x - S t c i y
  have zeroδ (c : Fin (m + 1)) (i : I) (x y : X) : δ 0 c i x y = 0 := by
    simp [δ, S]
  have stepδ (t : ℕ) (c : Fin (m + 1)) (i : I) (x y : X) :
      δ (t + 1) c i x y = δ t c i x y + (u t c i x - u t c i y) := by
    simp only [δ, S, Finset.sum_range_succ]
    ring
  have capU (j : ℕ) (hj : j < n) (c : Fin (m + 1)) (i : I) (x y : X) :
      |u j c i x - u j c i y| ≤ L * min (R j) (dist x y) := by
    by_cases h : col j = c
    · simpa only [u, if_pos h] using cap j hj i x y
    · simp only [u, if_neg h, sub_self, abs_zero]
      exact mul_nonneg hL (le_min ((hr j).le.trans (hband j)) dist_nonneg)
  have flatU (j : ℕ) (hj : j < n) (c : Fin (m + 1)) (i : I) (x y : X)
      (hd : dist x y < r j) : u j c i x = u j c i y := by
    simp only [u, flat j hj i x y hd]
  have prefix (t : ℕ) (ht : t ≤ n) (c : Fin (m + 1)) (i : I) (x y : X) :
      |δ t c i x y| ≤ L * r t := by
    induction t with
    | zero =>
      rw [zeroδ, abs_zero]
      exact mul_nonneg hL (hr 0).le
    | succ t ih =>
      have ht' : t < n := by omega
      have A := ih ht'.le
      have B : |u t c i x - u t c i y| ≤ L * R t :=
        (capU t ht' c i x y).trans
          (mul_le_mul_of_nonneg_left (min_le_left ..) hL)
      rw [stepδ]
      calc
        _ ≤ |δ t c i x y| + |u t c i x - u t c i y| := abs_add_le ..
        _ ≤ L * r t + L * R t := add_le_add A B
        _ = L * (r t + R t) := (mul_add ..).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hband t, hstep t]) hL
  have lip (t : ℕ) (ht : t ≤ n) (c : Fin (m + 1)) (i : I) (x y : X) :
      |δ t c i x y| ≤ 2 * L * dist x y := by
    induction t with
    | zero =>
      rw [zeroδ, abs_zero]
      positivity
    | succ t ih =>
      have ht' : t < n := by omega
      rw [stepδ]
      by_cases h : dist x y < r t
      · rw [flatU t ht' c i x y h, sub_self, add_zero]
        exact ih ht'.le
      · have A := (prefix t ht'.le c i x y).trans
            (mul_le_mul_of_nonneg_left (le_of_not_gt h) hL)
        have B : |u t c i x - u t c i y| ≤ L * dist x y :=
          (capU t ht' c i x y).trans
            (mul_le_mul_of_nonneg_left (min_le_right ..) hL)
        exact (abs_add_le ..).trans (by linarith only [A, B])
  have frozen (a t : ℕ) (hat : a ≤ t) (c : Fin (m + 1)) (i : I) (x y : X)
      (h : ∀ j, a ≤ j → j < t → u j c i x = u j c i y) :
      δ t c i x y = δ a c i x y := by
    induction t with
    | zero =>
      have ha : a = 0 := by omega
      rw [ha]
    | succ t ih =>
      by_cases he : a = t + 1
      · rw [he]
      have hat' : a ≤ t := by omega
      rw [stepδ, h t hat' (Nat.lt_succ_self _), sub_self, add_zero]
      exact ih hat' (fun j haj hjt => h j haj (Nat.lt_succ_of_lt hjt))
  have grow (s q : ℕ) : (2 : ℝ)^q * r s ≤ r (s + q) := by
    induction q with
    | zero => simp
    | succ q ih =>
      calc
        (2 : ℝ)^(q + 1) * r s = 2 * ((2 : ℝ)^q * r s) := by rw [pow_succ]; ring
        _ ≤ 2 * r (s + q) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ ≤ 2 * R (s + q) := mul_le_mul_of_nonneg_left (hband _) (by norm_num)
        _ ≤ r (s + (q + 1)) := by simpa only [Nat.add_assoc] using hstep (s + q)
  have mono : Monotone r := monotone_nat_of_le_succ (fun t => by
    linarith only [hr t, hband t, hstep t])
  refine ⟨S n, lip n le_rfl, ?_⟩
  intro j hj x y hl hu
  obtain ⟨i, hi⟩ := detect j hj x y hl hu
  refine ⟨col j, i, ?_⟩
  change dist x y / 4 ≤ |δ n (col j) i x y|
  have late : δ n (col j) i x y = δ (j + 1) (col j) i x y := by
    apply frozen (j + 1) n (by omega) (col j) i x y
    intro k hjk hkn
    have hd : dist x y < r (j + 1) := by linarith only [hu, hr j, hband j, hstep j]
    exact flatU k hkn (col j) i x y (hd.trans_le (mono hjk))
  have early : δ j (col j) i x y = δ (j - m) (col j) i x y := by
    apply frozen (j - m) j (Nat.sub_le ..) (col j) i x y
    intro t ht htj
    have hne : col t ≠ col j := by
      intro he
      have H := spacing htj he
      omega
    simp only [u, if_neg hne]
  have small : |δ j (col j) i x y| ≤ dist x y / 4 := by
    rw [early]
    by_cases hmj : m ≤ j
    · have G := grow (j - m) m
      rw [Nat.sub_add_cancel hmj] at G
      have K := mul_le_mul_of_nonneg_right hpalette (hr (j - m)).le
      have H := prefix (j - m) (by omega) (col j) i x y
      linarith only [H, K, G, hl]
    · have he : j - m = 0 := by omega
      rw [he, zeroδ, abs_zero]
      exact div_nonneg dist_nonneg (by norm_num)
  have eqv : g j i x - g j i y =
      δ (j + 1) (col j) i x y + (-δ j (col j) i x y) := by
    rw [stepδ]
    simp only [u, if_pos rfl]
    ring
  have tri : |g j i x - g j i y| ≤
      |δ (j + 1) (col j) i x y| + |δ j (col j) i x y| := by
    calc
      _ = |δ (j + 1) (col j) i x y + (-δ j (col j) i x y)| := congrArg abs eqv
      _ ≤ _ := by
        simpa only [abs_neg] using
          abs_add_le (δ (j + 1) (col j) i x y) (-δ j (col j) i x y)
  rw [late]
  linarith only [hi, tri, small]
```
