```lean
def walshMask {n : ℕ} (m : Cube n) : Cube n ≃ Cube n where
  toFun x i := if m i then !(x i) else x i
  invFun x i := if m i then !(x i) else x i
  left_inv x := by funext i; cases h : m i <;> simp [h]
  right_inv x := by funext i; cases h : m i <;> simp [h]

private theorem walshFlipInv {n : ℕ} (i : Fin n) (x : Cube n) :
    flipAt i (flipAt i x) = x := by
  funext j
  by_cases h : j = i
  · subst j; simp [flipAt]
  · simp [flipAt, Function.update_of_ne h]

private def walshFlipEquiv {n : ℕ} (i : Fin n) : Cube n ≃ Cube n where
  toFun := flipAt i
  invFun := flipAt i
  left_inv := walshFlipInv i
  right_inv := walshFlipInv i

private theorem walshCard {n : ℕ} (f : Cube n → ℝ) (i : Fin n) :
    (∑ x : Cube n, if f x ≠ f (flipAt i x) then (1 : ℝ) else 0) =
      ((sensitiveVertices f i).card : ℝ) := by
  classical
  rw [← Finset.sum_filter]
  simp [sensitiveVertices]

theorem walsh_slot_from_pairing {n : ℕ} (f : Cube n → ℝ) (m : Cube n)
    (hf : ∀ x, f x ^ 2 = 1)
    (hp : ∀ i x, 2 * (if f x ≠ f (flipAt i x) then (1 : ℝ) else 0) =
      (f x - f (flipAt i x)) * cubeCoord (walshMask m x) i) :
    averageSensitivity f ≤ Real.sqrt (n : ℝ) := by
  classical
  let Z := fun x : Cube n => ∑ i, cubeCoord (walshMask m x) i
  have hc (i : Fin n) : ((sensitiveVertices f i).card : ℝ) =
      ∑ x : Cube n, f x * cubeCoord (walshMask m x) i := by
    let w := fun x : Cube n => cubeCoord (walshMask m x) i
    have hw (x : Cube n) : w (flipAt i x) = -w x := by
      cases hm : m i <;> cases hx : x i <;> simp [w, walshMask, flipAt, cubeCoord, hm, hx]
    have hperm := (walshFlipEquiv i).sum_comp (fun x => f x * w x)
    change (∑ x : Cube n, f (flipAt i x) * w (flipAt i x)) = ∑ x, f x * w x at hperm
    simp_rw [hw, mul_neg, Finset.sum_neg_distrib] at hperm
    have he : (∑ x : Cube n, 2 * (if f x ≠ f (flipAt i x) then (1 : ℝ) else 0)) =
        ∑ x, (f x - f (flipAt i x)) * w x :=
      Finset.sum_congr rfl fun x _ => hp i x
    simp only [← Finset.mul_sum, sub_mul, Finset.sum_sub_distrib] at he
    change _ = ∑ x, f x * w x
    linarith only [he, hperm, walshCard f i]
  have hflux : averageSensitivity f = (∑ x : Cube n, f x * Z x) / (2 : ℝ)^n := by
    unfold averageSensitivity
    rw [← Finset.sum_div]
    simp_rw [hc]
    rw [Finset.sum_comm]
    simp only [Z, Finset.mul_sum]
  have hm' : (∑ x : Cube n, (∑ i, cubeCoord x i)^2) / (2 : ℝ)^n = n := by
    simpa [blockMoment] using (block_even_moments n).1 0
  have hpos : 0 < (2 : ℝ)^n := by positivity
  have hz : (∑ x : Cube n, Z x ^ 2) = (n : ℝ) * (2 : ℝ)^n := by
    calc
      _ = ∑ x : Cube n, (∑ i, cubeCoord x i)^2 :=
        (walshMask m).sum_comp (fun x => (∑ i, cubeCoord x i)^2)
      _ = _ := (div_eq_iff hpos.ne').mp hm'
  have hone : (∑ x : Cube n, f x ^ 2) = (2 : ℝ)^n := by
    simp [hf, Cube, Fintype.card_pi]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Cube n)) f Z
  rw [hone, hz] at hcs
  rw [hflux, div_le_iff₀ hpos]
  have hr : (Real.sqrt (n : ℝ) * (2 : ℝ)^n)^2 =
      (2 : ℝ)^n * ((n : ℝ) * (2 : ℝ)^n) := by
    rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ (n : ℝ))]
    ring
  rw [← hr] at hcs
  calc
    _ ≤ |∑ x : Cube n, f x * Z x| := le_abs_self _
    _ ≤ |Real.sqrt (n : ℝ) * (2 : ℝ)^n| := sq_le_sq.mp hcs
    _ = _ := abs_of_nonneg (by positivity)

private theorem walshPairScalar (u v s : ℝ) (hs : s = 1 ∨ s = -1)
    (ho : 0 ≤ (u-v)*s) :
    2 * (if thresholdSign u ≠ thresholdSign v then (1 : ℝ) else 0) =
      (thresholdSign u - thresholdSign v) * s := by
  rcases hs with hs | hs <;> subst s <;> by_cases hu : 0 ≤ u <;> by_cases hv : 0 ≤ v <;>
    norm_num [thresholdSign, hu, hv] <;> linarith

theorem walsh_affine_slot_bound {n : ℕ} (b : ℝ) (a : Fin n → ℝ) :
    averageSensitivity (fun x : Cube n => thresholdSign (b + ∑ j, a j * cubeCoord x j))
      ≤ Real.sqrt (n : ℝ) := by
  classical
  let m : Cube n := fun i => decide (a i < 0)
  let u := fun x : Cube n => b + ∑ j, a j * cubeCoord x j
  apply walsh_slot_from_pairing _ m
  · intro x
    unfold thresholdSign
    split_ifs <;> norm_num
  · intro i x
    change 2 * (if thresholdSign (u x) ≠ thresholdSign (u (flipAt i x)) then (1 : ℝ) else 0) = _
    apply walshPairScalar
    · unfold cubeCoord
      split_ifs <;> simp
    · have hsum : (∑ j : Fin n, (a j * cubeCoord x j - a j * cubeCoord (flipAt i x) j))
          = 2 * a i * cubeCoord x i := by
        rw [Finset.sum_eq_single i]
        · cases hx : x i <;> simp [cubeCoord, flipAt, hx] <;> ring
        · intro j _ hji
          simp [cubeCoord, flipAt, Function.update_of_ne hji]
        · simp
      rw [Finset.sum_sub_distrib] at hsum
      have hd : u x - u (flipAt i x) = 2 * a i * cubeCoord x i := by
        dsimp only [u]
        linarith only [hsum]
      rw [hd]
      by_cases ha : a i < 0 <;> cases hx : x i <;>
        simp [m, walshMask, cubeCoord, ha, hx] <;> linarith

private theorem walsh_total {n : ℕ} (f : Cube n → ℝ) :
    averageSensitivity f * (2 : ℝ)^n =
      ∑ x : Cube n, ∑ i : Fin n, if f x ≠ f (flipAt i x) then (1 : ℝ) else 0 := by
  classical
  unfold averageSensitivity
  rw [← Finset.sum_div, div_mul_cancel₀ _ (by positivity), Finset.sum_comm]
  simp_rw [walshCard]

theorem walsh_disjoint_slot {k n : ℕ} (slot : Fin k → Option (Fin n))
    (b : ℝ) (a : Fin k → ℝ) :
    let g := fun z : Cube k => thresholdSign (b + ∑ j, a j * cubeCoord z j)
    (∑ z : Cube k, ∑ i : Fin n,
      if g z ≠ g (walshMask (fun j => decide (slot j = some i)) z) then (1 : ℝ) else 0)
      / (2 : ℝ)^k ≤ Real.sqrt (n : ℝ) := by
  classical
  intro g
  let M := fun (x : Cube n) (j : Fin k) => match slot j with
    | none => false
    | some i => !(x i)
  let F := fun (z : Cube k) (x : Cube n) => g (walshMask (M x) z)
  let v := fun (i : Fin n) (z : Cube k) =>
    if g z ≠ g (walshMask (fun j => decide (slot j = some i)) z) then (1 : ℝ) else 0
  have haff (z : Cube k) : averageSensitivity (F z) ≤ Real.sqrt (n : ℝ) := by
    let c := fun j => a j * cubeCoord z j
    let q := fun (j : Fin k) (i : Fin n) => if slot j = some i then c j else 0
    have hc (x : Cube n) (j : Fin k) : a j * cubeCoord (walshMask (M x) z) j =
        (if slot j = none then c j else 0) + ∑ i : Fin n, q j i * cubeCoord x i := by
      cases h : slot j with
      | none => simp [M, walshMask, c, q, cubeCoord, h]
      | some t =>
        rw [Finset.sum_eq_single t]
        · cases ht : x t <;> cases hj : z j <;> simp [M, walshMask, c, q, cubeCoord, h, ht, hj]
        · intro i _ hi
          simp [q, h, Ne.symm hi]
        · simp
    have hF : F z = fun x : Cube n => thresholdSign
        ((b + ∑ j, if slot j = none then c j else 0) +
          ∑ i : Fin n, (∑ j : Fin k, q j i) * cubeCoord x i) := by
      funext x
      dsimp only [F, g]
      simp_rw [hc, Finset.sum_mul]
      rw [Finset.sum_add_distrib, ← add_assoc,
        Finset.sum_comm (f := fun j i => q j i * cubeCoord x i)]
    rw [hF]
    exact walsh_affine_slot_bound _ _
  have he (x : Cube n) :
      (∑ z : Cube k, ∑ i : Fin n,
        if F z x ≠ F z (flipAt i x) then (1 : ℝ) else 0) = ∑ z, ∑ i, v i z := by
    have hflip (i : Fin n) (z : Cube k) :
        walshMask (M (flipAt i x)) z =
          walshMask (fun j => decide (slot j = some i)) (walshMask (M x) z) := by
      funext j
      cases h : slot j with
      | none => simp [M, walshMask, h]
      | some t =>
        by_cases ht : t = i
        · subst t; cases hx : x i <;> simp [M, walshMask, flipAt, h, hx]
        · simp [M, walshMask, flipAt, h, ht]
    calc
      _ = ∑ z : Cube k, ∑ i : Fin n, v i (walshMask (M x) z) := by
        dsimp only [F, v]
        simp_rw [hflip]
      _ = _ := (walshMask (M x)).sum_comp (fun z => ∑ i, v i z)
  have H : (∑ z : Cube k, ∑ i : Fin n, v i z) * (2 : ℝ)^n ≤
      (∑ _z : Cube k, Real.sqrt (n : ℝ)) * (2 : ℝ)^n := by
    calc
      _ = ∑ x : Cube n, ∑ z : Cube k, ∑ i : Fin n,
          if F z x ≠ F z (flipAt i x) then (1 : ℝ) else 0 := by
        simp_rw [he]
        simp [Cube, Fintype.card_pi, mul_comm]
      _ = ∑ z : Cube k, averageSensitivity (F z) * (2 : ℝ)^n := by
        rw [Finset.sum_comm]
        simp_rw [walsh_total]
      _ ≤ _ := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (haff z) (by positivity)
  have H' := (mul_le_mul_iff_of_pos_right (by positivity : 0 < (2 : ℝ)^n)).mp H
  apply (div_le_iff₀ (by positivity : 0 < (2 : ℝ)^k)).mpr
  simpa [v, Cube, Fintype.card_pi, mul_comm] using H'

def walshStep {k n : ℕ} (s : Fin k → Option (Fin n)) (i : Fin n) : Cube k ≃ Cube k :=
  walshMask (fun j => decide (s j = some i))

def walshWalk {k n : ℕ} : List (Fin k → Option (Fin n)) → Fin n → Cube k → Cube k
  | [], _, z => z
  | s :: L, i, z => walshWalk L i (walshStep s i z)

noncomputable def walshDiff (a b : ℝ) : ℝ := if a ≠ b then 1 else 0

private theorem walshTri (a b c : ℝ) :
    walshDiff a c ≤ walshDiff a b + walshDiff b c := by
  by_cases h : a = b
  · subst b; simp [walshDiff]
  · by_cases h' : b = c
    · subst c; simp [walshDiff]
    · by_cases he : a = c
      · subst c; norm_num [walshDiff, h, Ne.symm h]
      · norm_num [walshDiff, h, h', he]

theorem walsh_schedule_bound {k n : ℕ} (L : List (Fin k → Option (Fin n)))
    (b : ℝ) (a : Fin k → ℝ) :
    let g := fun z : Cube k => thresholdSign (b + ∑ j, a j * cubeCoord z j)
    (∑ i : Fin n, ∑ z : Cube k, walshDiff (g z) (g (walshWalk L i z))) ≤
      (L.length : ℝ) * Real.sqrt (n : ℝ) * (2 : ℝ)^k := by
  classical
  intro g
  induction L with
  | nil => simp [walshWalk, walshDiff]
  | cons s L ih =>
    have hs : (∑ i : Fin n, ∑ z : Cube k, walshDiff (g z) (g (walshStep s i z))) ≤
        Real.sqrt (n : ℝ) * (2 : ℝ)^k := by
      rw [Finset.sum_comm]
      exact (div_le_iff₀ (by positivity : 0 < (2 : ℝ)^k)).mp (walsh_disjoint_slot s b a)
    have hperm (i : Fin n) :
        (∑ z : Cube k, walshDiff (g (walshStep s i z)) (g (walshWalk L i (walshStep s i z)))) =
          ∑ z : Cube k, walshDiff (g z) (g (walshWalk L i z)) :=
      (walshStep s i).sum_comp (fun z => walshDiff (g z) (g (walshWalk L i z)))
    calc
      _ ≤ ∑ i : Fin n, ∑ z : Cube k, (walshDiff (g z) (g (walshStep s i z)) +
            walshDiff (g (walshStep s i z)) (g (walshWalk L i (walshStep s i z)))) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun z _ => walshTri _ _ _
      _ = (∑ i : Fin n, ∑ z : Cube k, walshDiff (g z) (g (walshStep s i z))) +
          (∑ i : Fin n, ∑ z : Cube k, walshDiff (g z) (g (walshWalk L i z))) := by
        simp only [Finset.sum_add_distrib, hperm]
      _ ≤ _ := by
        simp only [List.length_cons, Nat.cast_succ]
        linarith only [hs, ih]

theorem walsh_uniform_of_translations {n k : ℕ} (H : Cube n → Cube k)
    (ht : ∀ s : Cube k, ∃ t : Cube n, ∀ x, H (walshMask t x) = walshMask s (H x))
    (v : Cube k → ℝ) :
    (∑ x : Cube n, v (H x)) * (2 : ℝ)^k = (∑ z : Cube k, v z) * (2 : ℝ)^n := by
  classical
  have hsum (s : Cube k) : (∑ x : Cube n, v (walshMask s (H x))) = ∑ x, v (H x) := by
    obtain ⟨t, h⟩ := ht s
    simpa only [h] using (walshMask t).sum_comp (fun x => v (H x))
  have hx (x : Cube n) : (∑ s : Cube k, v (walshMask s (H x))) = ∑ z, v z := by
    calc
      _ = ∑ s : Cube k, v (walshMask (H x) s) := by
        apply Finset.sum_congr rfl
        intro s _
        apply congrArg v
        funext j
        cases h : s j <;> cases h' : H x j <;> simp [walshMask, h, h']
      _ = _ := (walshMask (H x)).sum_comp v
  calc
    _ = ∑ s : Cube k, ∑ x : Cube n, v (walshMask s (H x)) := by
      simp_rw [hsum]
      simp [Cube, Fintype.card_pi, mul_comm]
    _ = _ := by
      rw [Finset.sum_comm]
      simp_rw [hx]
      simp [Cube, Fintype.card_pi, mul_comm]

theorem walsh_independent_schedule {n k : ℕ} (H : Cube n → Cube k)
    (L : List (Fin k → Option (Fin n)))
    (ht : ∀ s : Cube k, ∃ t : Cube n, ∀ x, H (walshMask t x) = walshMask s (H x))
    (hflip : ∀ i x, H (flipAt i x) = walshWalk L i (H x))
    (b : ℝ) (a : Fin k → ℝ) :
    averageSensitivity (fun x => thresholdSign (b + ∑ j, a j * cubeCoord (H x) j)) ≤
      (L.length : ℝ) * Real.sqrt (n : ℝ) := by
  classical
  let g := fun z : Cube k => thresholdSign (b + ∑ j, a j * cubeCoord z j)
  let v := fun z : Cube k => ∑ i : Fin n, walshDiff (g z) (g (walshWalk L i z))
  have hav : averageSensitivity (g ∘ H) * (2 : ℝ)^n = ∑ x, v (H x) := by
    rw [walsh_total]
    simp only [Function.comp_apply, v, walshDiff, hflip]
  have hconst := walsh_uniform_of_translations H ht v
  have hsum : (∑ z : Cube k, v z) ≤ (L.length : ℝ) * Real.sqrt (n : ℝ) * (2 : ℝ)^k := by
    dsimp only [v]
    rw [Finset.sum_comm]
    exact walsh_schedule_bound L b a
  change averageSensitivity (g ∘ H) ≤ _
  apply (mul_le_mul_iff_of_pos_right (by positivity : 0 < (2 : ℝ)^n)).mp
  apply (mul_le_mul_iff_of_pos_right (by positivity : 0 < (2 : ℝ)^k)).mp
  rw [hav, hconst]
  calc
    _ ≤ ((L.length : ℝ) * Real.sqrt (n : ℝ) * (2 : ℝ)^k) * (2 : ℝ)^n :=
      mul_le_mul_of_nonneg_right hsum (by positivity)
    _ = _ := by ring
```
