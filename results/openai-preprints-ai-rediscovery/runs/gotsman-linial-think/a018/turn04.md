```lean
noncomputable section

private theorem icBack {n : ℕ} (i : Fin n) (x : Cube n) :
    flipAt i (flipAt i x) = x := by
  funext j
  by_cases h : j = i
  · subst j
    simp [flipAt]
  · simp [flipAt, h]

private theorem icFlipSum {n : ℕ} (i : Fin n) (g : Cube n → ℝ) :
    (∑ x, g (flipAt i x)) = ∑ x, g x := by
  let e : Cube n ≃ Cube n := ⟨flipAt i, flipAt i, icBack i, icBack i⟩
  exact e.sum_comp g

-- A bounded height can pay for an edge by increasing by at least one.
-- It need not encode the color by parity, and its increments can exceed one.
theorem orientedHeightSensitivity {n : ℕ} (f H : Cube n → ℝ)
    (s : Fin n → Bool) (R : ℝ) (hR : 0 ≤ R) (hH : ∀ x, |H x| ≤ R)
    (hstep : ∀ i x, x i = s i →
      (if f x ≠ f (flipAt i x) then (1 : ℝ) else 0) ≤ H x - H (flipAt i x)) :
    averageSensitivity f ≤ 2 * R * Real.sqrt n := by
  classical
  by_cases hn : n = 0
  · subst n
    simp [averageSensitivity]
  let t := Real.sqrt (n : ℝ)
  have ht : 0 < t := Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero hn)
  have ht2 : t^2 = (n : ℝ) := Real.sq_sqrt (by positivity)
  let rot (x : Cube n) (j : Fin n) := if s j then x j else !(x j)
  have back (x : Cube n) : rot (rot x) = x := by
    funext j
    cases h : s j <;> simp [rot, h]
  let e : Cube n ≃ Cube n := ⟨rot, rot, back, back⟩
  let u (i : Fin n) (x : Cube n) := cubeCoord (rot x) i
  let Z (x : Cube n) := ∑ i, u i x
  let D (i : Fin n) (x : Cube n) : ℝ := if f x ≠ f (flipAt i x) then 1 else 0
  have cnt : (((Finset.univ : Finset (Cube n)).card : ℕ) : ℝ) = 2^n := by
    simp [Cube]
  have mom : (∑ x, (Z x)^2) = (2 : ℝ)^n * n := by
    have hm := (block_even_moments n).1 (0 : ℝ)
    simp only [blockMoment, zero_add, zero_pow (by decide : 2 ≠ 0)] at hm
    have he := e.sum_comp (fun x : Cube n => (∑ i, cubeCoord x i)^2)
    change (∑ x, (Z x)^2) = _ at he
    rw [he, (div_eq_iff (by positivity)).mp hm, mul_comm]
  have absZ : (∑ x, |Z x|) ≤ (2 : ℝ)^n * t := by
    apply (mul_le_mul_iff_of_pos_left (show 0 < 2*t by positivity)).mp
    calc
      _ = ∑ x, (2*t)*|Z x| := Finset.mul_sum ..
      _ ≤ ∑ x, ((Z x)^2 + (n : ℝ)) := Finset.sum_le_sum fun x _ => by
        nlinarith only [sq_nonneg (|Z x| - t), sq_abs (Z x), ht2]
      _ = _ := by
        rw [Finset.sum_add_distrib, mom, Finset.sum_const, nsmul_eq_mul, cnt, ← ht2]
        ring
  have flipU (i : Fin n) (x : Cube n) : u i (flipAt i x) = -u i x := by
    cases h : s i <;> cases k : x i <;> norm_num [u, rot, flipAt, cubeCoord, h, k]
  have step (i : Fin n) (x : Cube n) :
      D i x ≤ H x * u i x - H (flipAt i x) * u i x := by
    by_cases h : x i = s i
    · have hv : u i x = 1 := by
        cases k : s i <;> simp [u, rot, cubeCoord, h, k]
      simpa only [hv, mul_one, D] using
        (show (if f x ≠ f (flipAt i x) then (1 : ℝ) else 0) ≤
          H x * u i x - H (flipAt i x) * u i x by simpa [hv] using hstep i x h)
    · have hh : flipAt i x i = s i := by
        cases k : s i <;> cases l : x i <;> simp_all [flipAt]
      have hv : u i x = -1 := by
        cases k : s i <;> cases l : x i <;> simp_all [u, rot, cubeCoord]
      have h' := hstep i (flipAt i x) hh
      rw [icBack] at h'
      rw [D, ne_comm (a := f x) (b := f (flipAt i x)), hv]
      linarith only [h']
  have hi (i : Fin n) : ((sensitiveVertices f i).card : ℝ) ≤
      2 * ∑ x, H x * u i x := by
    have swap := icFlipSum i (fun x => H (flipAt i x) * u i x)
    simp only [icBack, flipU, mul_neg, Finset.sum_neg_distrib] at swap
    have hd : (∑ x, D i x) = ((sensitiveVertices f i).card : ℝ) := by
      unfold D
      rw [← Finset.sum_filter]
      simp [sensitiveVertices]
    have h := Finset.sum_le_sum (s := Finset.univ) (fun x _ => step i x)
    rw [hd, Finset.sum_sub_distrib, ← swap] at h
    linarith only [h]
  unfold averageSensitivity
  rw [← Finset.sum_div]
  apply (div_le_iff₀ (by positivity)).2
  calc
    _ ≤ ∑ i, 2 * ∑ x, H x * u i x := Finset.sum_le_sum fun i _ => hi i
    _ = 2 * ∑ x, H x * Z x := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp only [Z, Finset.mul_sum]
    _ ≤ 2 * (R * ∑ x, |Z x|) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro x _
      exact (le_abs_self _).trans (by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hH x) (abs_nonneg _))
    _ ≤ 2 * (R * ((2 : ℝ)^n * t)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left absZ hR) (by norm_num)
    _ = _ := by dsimp [t]; ring

def inertiaPos {r : ℕ} (a : Fin r → ℝ) : ℕ :=
  (Finset.univ.filter fun j => 0 < a j).card

-- The two forms may be diagonalized in completely different bases.
theorem inertiaPosComparison {r : ℕ} (a b : Fin r → ℝ)
    (E : (Fin r → ℝ) ≃ₗ[ℝ] (Fin r → ℝ))
    (hle : ∀ z, (∑ j, a j * (z j)^2) ≤ ∑ j, b j * (E z j)^2) :
    inertiaPos a ≤ inertiaPos b := by
  classical
  let A := {j : Fin r // 0 < a j}
  let B := {j : Fin r // 0 < b j}
  let inc : (A → ℝ) →ₗ[ℝ] (Fin r → ℝ) :=
    { toFun := fun z j => if h : 0 < a j then z ⟨j,h⟩ else 0
      map_add' := by
        intro z w
        funext j
        by_cases h : 0 < a j <;> simp [h]
      map_smul' := by
        intro c z
        funext j
        by_cases h : 0 < a j <;> simp [h] }
  let proj : (Fin r → ℝ) →ₗ[ℝ] (B → ℝ) :=
    { toFun := fun z j => z j.val
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let M := proj.comp (E.toLinearMap.comp inc)
  have ker (v : A → ℝ) (hv : M v = 0) : v = 0 := by
    by_contra hn
    obtain ⟨i, hi⟩ : ∃ i : A, v i ≠ 0 := by
      by_contra! he
      exact hn (funext he)
    have hpos : 0 < ∑ j, a j * (inc v j)^2 := by
      apply Finset.sum_pos'
      · intro j _
        by_cases hj : 0 < a j
        · exact mul_nonneg hj.le (sq_nonneg _)
        · simp [inc, hj]
      · refine ⟨i.val, Finset.mem_univ _, ?_⟩
        have hval : inc v i.val = v i := by simp [inc, i.property]
        rw [hval]
        exact mul_pos i.property (sq_pos_of_ne_zero hi)
    have hnon : (∑ j, b j * (E (inc v) j)^2) ≤ 0 := by
      apply Finset.sum_nonpos
      intro j _
      by_cases hj : 0 < b j
      · have hvj := congrFun hv (⟨j,hj⟩ : B)
        change E (inc v) j = 0 at hvj
        simp [hvj]
      · exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hj) (sq_nonneg _)
    exact (not_lt_of_ge hnon) (lt_of_lt_of_le hpos (hle (inc v)))
  have inj : Function.Injective M := by
    intro v w h
    apply sub_eq_zero.mp
    apply ker
    rw [map_sub, h, sub_self]
  have hdim := LinearMap.finrank_le_finrank_of_injective M inj
  simpa [A, B, inertiaPos, Fintype.card_subtype] using hdim

-- In particular, arbitrary colorings of the inertia of a signed
-- Loewner-monotone symmetric pencil have sensitivity at most 2r sqrt(n).
-- U supplies a congruence diagonalization separately at each vertex.
theorem inertiaColorSensitivity {n r : ℕ} (a : Cube n → Fin r → ℝ)
    (U : Cube n → ((Fin r → ℝ) ≃ₗ[ℝ] (Fin r → ℝ))) (s : Fin n → Bool)
    (hQ : ∀ i x, x i = s i → ∀ z,
      (∑ j, a (flipAt i x) j * (U (flipAt i x) z j)^2) ≤
        ∑ j, a x j * (U x z j)^2)
    (color : ℕ → ℕ → ℝ) :
    averageSensitivity (fun x => color (inertiaPos (a x)) (inertiaPos (fun j => -a x j))) ≤
      2 * (r : ℝ) * Real.sqrt n := by
  classical
  let P (x : Cube n) := inertiaPos (a x)
  let N (x : Cube n) := inertiaPos (fun j => -a x j)
  let H (x : Cube n) : ℝ := (P x : ℝ) - N x
  have cap (b : Fin r → ℝ) : inertiaPos b ≤ r := by
    simpa [inertiaPos] using
      (Finset.card_le_card (Finset.filter_subset (fun j => 0 < b j) Finset.univ))
  apply orientedHeightSensitivity _ H s (r : ℝ) (by positivity)
  · intro x
    have hp : (P x : ℝ) ≤ r := by exact_mod_cast cap (a x)
    have hn : (N x : ℝ) ≤ r := by exact_mod_cast cap (fun j => -a x j)
    have hp0 : 0 ≤ (P x : ℝ) := by positivity
    have hn0 : 0 ≤ (N x : ℝ) := by positivity
    dsimp only [H]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro i x hx
    let y := flipAt i x
    have hp : P y ≤ P x := by
      apply inertiaPosComparison _ _ ((U y).symm.trans (U x))
      intro v
      simpa [y] using hQ i x hx ((U y).symm v)
    have hn : N x ≤ N y := by
      apply inertiaPosComparison _ _ ((U x).symm.trans (U y))
      intro v
      simpa [y, neg_mul, Finset.sum_neg_distrib] using neg_le_neg (hQ i x hx ((U x).symm v))
    change (if color (P x) (N x) ≠ color (P y) (N y) then (1 : ℝ) else 0) ≤
      ((P x : ℝ) - N x) - ((P y : ℝ) - N y)
    split_ifs with hc
    · have hne : ¬ (P x = P y ∧ N x = N y) := fun h =>
        hc (congrArg₂ color h.1 h.2)
      have hh : P y + N x + 1 ≤ P x + N y := by omega
      have hh' : (P y : ℝ) + N x + 1 ≤ (P x : ℝ) + N y := by exact_mod_cast hh
      linarith
    · have hp' : (P y : ℝ) ≤ P x := by exact_mod_cast hp
      have hn' : (N x : ℝ) ≤ N y := by exact_mod_cast hn
      linarith

private theorem icDetColor {r : ℕ} (a : Fin r → ℝ) :
    thresholdSign (∏ j, a j) =
      if inertiaPos a + inertiaPos (fun j => -a j) = r
      then (-1 : ℝ) ^ inertiaPos (fun j => -a j) else 1 := by
  classical
  let P := Finset.univ.filter fun j => 0 < a j
  let N := Finset.univ.filter fun j => 0 < -a j
  let S := Finset.univ.filter fun j => a j ≠ 0
  have union : P ∪ N = S := by
    ext j
    simp only [P, N, S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (h | h) <;> exact fun e => by rw [e] at h; linarith
    · intro h
      rcases lt_or_gt_of_ne h with h | h
      · exact Or.inr (neg_pos.mpr h)
      · exact Or.inl h
  have dis : Disjoint P N := by
    apply Finset.disjoint_left.mpr
    intro j h k
    have h' : 0 < a j := (Finset.mem_filter.mp h).2
    have k' : 0 < -a j := (Finset.mem_filter.mp k).2
    linarith
  have num : inertiaPos a + inertiaPos (fun j => -a j) = S.card := by
    rw [← union, Finset.card_union_of_disjoint dis]
    rfl
  have full : inertiaPos a + inertiaPos (fun j => -a j) = r ↔ ∀ j, a j ≠ 0 := by
    rw [num]
    constructor
    · intro h j
      have he : S = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simpa using h.ge)
      have hm : j ∈ S := by rw [he]; exact Finset.mem_univ _
      exact (Finset.mem_filter.mp hm).2
    · intro h
      simp [S, h]
  by_cases h : ∀ j, a j ≠ 0
  · rw [if_pos (full.mpr h)]
    have fact (j : Fin r) : a j = (if 0 < -a j then (-1 : ℝ) else 1) * |a j| := by
      rcases lt_or_ge (a j) 0 with k | k
      · simp [neg_pos.mpr k, abs_of_neg k]
      · simp [not_lt.mpr (neg_nonpos.mpr k), abs_of_nonneg k]
    have prod : (∏ j, a j) = (-1 : ℝ)^inertiaPos (fun j => -a j) * ∏ j, |a j| := by
      calc
        _ = ∏ j, ((if 0 < -a j then (-1 : ℝ) else 1) * |a j|) :=
          Finset.prod_congr rfl fun j _ => fact j
        _ = _ := by
          rw [Finset.prod_mul_distrib, ← Finset.prod_filter]
          simp [inertiaPos]
    have hp : 0 < ∏ j, |a j| := Finset.prod_pos fun j _ => abs_pos.mpr (h j)
    have sign (k : ℕ) : (-1 : ℝ)^k = 1 ∨ (-1 : ℝ)^k = -1 := by
      induction k with
      | zero => simp
      | succ k ih => rcases ih with h | h <;> simp [pow_succ, h]
    rw [prod]
    rcases sign (inertiaPos (fun j => -a j)) with e | e
    · simp [e, thresholdSign, hp.le]
    · simp [e, thresholdSign, not_le.mpr (neg_lt_zero.mpr hp), hp.not_ge]
  · rw [if_neg (fun e => h (full.mp e))]
    push_neg at h
    obtain ⟨j,hj⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ j) hj]
    norm_num [thresholdSign]

theorem diagonalizedPencilThresholdSensitivity {n r : ℕ} (a : Cube n → Fin r → ℝ)
    (U : Cube n → ((Fin r → ℝ) ≃ₗ[ℝ] (Fin r → ℝ))) (s : Fin n → Bool)
    (hQ : ∀ i x, x i = s i → ∀ z,
      (∑ j, a (flipAt i x) j * (U (flipAt i x) z j)^2) ≤
        ∑ j, a x j * (U x z j)^2) :
    averageSensitivity (fun x => thresholdSign (∏ j, a x j)) ≤ 2 * (r : ℝ) * Real.sqrt n := by
  simp_rw [icDetColor]
  exact inertiaColorSensitivity a U s hQ (fun p m => if p+m = r then (-1 : ℝ)^m else 1)

end
```
