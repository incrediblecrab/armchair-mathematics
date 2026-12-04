```lean
theorem lr_edge_flux (a b d x : ℝ) (hx : x = 1 ∨ x = -1)
    (hab : a - b = 2*x*d) :
    2 * (if thresholdSign a ≠ thresholdSign b then (1 : ℝ) else 0) =
      (thresholdSign a - thresholdSign b) * x * thresholdSign d := by
  rcases hx with rfl | rfl <;>
    by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b <;> by_cases hd : 0 ≤ d <;>
    norm_num [thresholdSign, ha, hb, hd] <;> linarith

theorem lr_diag_dom (a d m x : ℝ) (hx : x = 1 ∨ x = -1) :
    (thresholdSign a + thresholdSign m) * x * thresholdSign d ≤
      (thresholdSign a + thresholdSign m) * x * thresholdSign (d + m*x) := by
  rcases hx with rfl | rfl <;>
    simp only [thresholdSign, mul_one, mul_neg_one] <;>
    split_ifs <;> norm_num <;> linarith

theorem lr_paired_flux (a b d m x : ℝ) (hx : x = 1 ∨ x = -1)
    (hab : a - b = 2*x*d) :
    2 * (if thresholdSign a ≠ thresholdSign b then (1 : ℝ) else 0) ≤
      (thresholdSign a + thresholdSign m) * x * thresholdSign (d + m*x) +
      (thresholdSign b + thresholdSign m) * (-x) * thresholdSign (d + m*(-x)) := by
  have hneg : -x = 1 ∨ -x = -1 := by rcases hx with rfl | rfl <;> norm_num
  rw [lr_edge_flux a b d x hx hab]
  calc
    _ = (thresholdSign a + thresholdSign m) * x * thresholdSign d +
        (thresholdSign b + thresholdSign m) * (-x) * thresholdSign d := by ring
    _ ≤ _ := add_le_add (lr_diag_dom a d m x hx) (lr_diag_dom b d m (-x) hneg)

theorem lr_flip_flip {n : ℕ} (i : Fin n) (x : Cube n) :
    flipAt i (flipAt i x) = x := by
  funext j
  by_cases h : j = i
  · subst j
    simp [flipAt]
  · simp [flipAt, h]

def lrFlipPerm {n : ℕ} (i : Fin n) : Cube n ≃ Cube n where
  toFun := flipAt i
  invFun := flipAt i
  left_inv := lr_flip_flip i
  right_inv := lr_flip_flip i

theorem lr_coord_flip {n : ℕ} (i : Fin n) (x : Cube n) :
    cubeCoord (flipAt i x) i = -cubeCoord x i := by
  cases h : x i <;> simp [cubeCoord, flipAt, h]

theorem lr_coordinate_bound {n : ℕ} (q g : Cube n → ℝ) (i : Fin n) (m : ℝ)
    (hdiff : ∀ x, q x - q (flipAt i x) =
      2 * cubeCoord x i * (g x - m * cubeCoord x i))
    (hflip : ∀ x, g (flipAt i x) = g x - 2*m*cubeCoord x i) :
    ((sensitiveVertices (fun x => thresholdSign (q x)) i).card : ℝ) ≤
      ∑ x : Cube n,
        (thresholdSign (q x) + thresholdSign m) * cubeCoord x i * thresholdSign (g x) := by
  classical
  let F (x : Cube n) :=
    (thresholdSign (q x) + thresholdSign m) * cubeCoord x i * thresholdSign (g x)
  have pair (x : Cube n) :
      2 * (if thresholdSign (q x) ≠ thresholdSign (q (flipAt i x)) then (1 : ℝ) else 0)
        ≤ F x + F (flipAt i x) := by
    have hx : cubeCoord x i = 1 ∨ cubeCoord x i = -1 := by
      cases h : x i <;> simp [cubeCoord, h]
    have h := lr_paired_flux (q x) (q (flipAt i x))
      (g x - m*cubeCoord x i) m (cubeCoord x i) hx (hdiff x)
    have h₁ : g x - m*cubeCoord x i + m*cubeCoord x i = g x := by ring
    have h₂ : g x - m*cubeCoord x i + m*(-cubeCoord x i) = g (flipAt i x) := by
      rw [hflip]
      ring
    rw [h₁, h₂] at h
    simpa only [F, lr_coord_flip] using h
  have total := Finset.sum_le_sum (s := (Finset.univ : Finset (Cube n))) (fun x _ => pair x)
  have perm : (∑ x : Cube n, F (flipAt i x)) = ∑ x : Cube n, F x :=
    Equiv.sum_comp (lrFlipPerm i) F
  rw [← Finset.mul_sum, Finset.sum_add_distrib, perm] at total
  have cnt : (∑ x : Cube n,
      if thresholdSign (q x) ≠ thresholdSign (q (flipAt i x)) then (1 : ℝ) else 0) =
      ((sensitiveVertices (fun x => thresholdSign (q x)) i).card : ℝ) := by
    rw [← Finset.sum_filter]
    simp [sensitiveVertices]
  rw [cnt] at total
  change _ ≤ ∑ x : Cube n, F x
  linarith only [total]

noncomputable def lrOrient {n : ℕ} (m : Fin n → ℝ) (x : Cube n) : Cube n :=
  fun i => if 0 ≤ m i then x i else !(x i)

theorem lr_orient_twice {n : ℕ} (m : Fin n → ℝ) (x : Cube n) :
    lrOrient m (lrOrient m x) = x := by
  funext i
  by_cases h : 0 ≤ m i <;> simp [lrOrient, h]

noncomputable def lrOrientEquiv {n : ℕ} (m : Fin n → ℝ) : Cube n ≃ Cube n where
  toFun := lrOrient m
  invFun := lrOrient m
  left_inv := lr_orient_twice m
  right_inv := lr_orient_twice m

theorem lr_coord_orient {n : ℕ} (m : Fin n → ℝ) (x : Cube n) (i : Fin n) :
    cubeCoord (lrOrient m x) i = thresholdSign (m i) * cubeCoord x i := by
  by_cases h : 0 ≤ m i <;> cases h' : x i <;>
    simp [lrOrient, cubeCoord, thresholdSign, h, h']

theorem lr_sign_mul_le_abs (a t : ℝ) : thresholdSign a * t ≤ |t| := by
  by_cases h : 0 ≤ a
  · rw [thresholdSign, if_pos h, one_mul]
    exact le_abs_self _
  · rw [thresholdSign, if_neg h, neg_one_mul]
    exact neg_le_abs _

theorem lr_width_bound {n : ℕ} (q : Cube n → ℝ) (g : Fin n → Cube n → ℝ)
    (m : Fin n → ℝ) (U : Cube n → ℝ)
    (hdiff : ∀ i x, q x - q (flipAt i x) =
      2 * cubeCoord x i * (g i x - m i * cubeCoord x i))
    (hflip : ∀ i x, g i (flipAt i x) = g i x - 2*m i*cubeCoord x i)
    (hU : ∀ x y, |∑ i : Fin n, cubeCoord x i * thresholdSign (g i y)| ≤ U x) :
    averageSensitivity (fun x => thresholdSign (q x)) ≤
      (2 * ∑ x : Cube n, U x) / (2 : ℝ)^n := by
  classical
  have point (x : Cube n) :
      (∑ i : Fin n, (thresholdSign (q x) + thresholdSign (m i)) *
        cubeCoord x i * thresholdSign (g i x)) ≤ U x + U (lrOrient m x) := by
    calc
      _ = thresholdSign (q x) * (∑ i : Fin n, cubeCoord x i * thresholdSign (g i x)) +
          ∑ i : Fin n, cubeCoord (lrOrient m x) i * thresholdSign (g i x) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [lr_coord_orient]
        ring
      _ ≤ _ := add_le_add ((lr_sign_mul_le_abs _ _).trans (hU x x))
        ((le_abs_self _).trans (hU (lrOrient m x) x))
  have hc := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n)))
    (fun i _ => lr_coordinate_bound q (g i) i (m i) (hdiff i) (hflip i))
  rw [Finset.sum_comm] at hc
  have ht := Finset.sum_le_sum (s := (Finset.univ : Finset (Cube n))) (fun x _ => point x)
  have perm : (∑ x : Cube n, U (lrOrient m x)) = ∑ x : Cube n, U x :=
    Equiv.sum_comp (lrOrientEquiv m) U
  rw [Finset.sum_add_distrib, perm] at ht
  unfold averageSensitivity
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith only [hc.trans ht]

noncomputable def lrPeak (s : ℝ) : (n : ℕ) → Cube n → ℝ
  | 0, _ => 0
  | n+1, x => max 0 (s * cubeCoord x 0 + lrPeak s n (fun i => x i.succ))

noncomputable def lrPrefixSum {n : ℕ} (x : Cube n) (k : ℕ) : ℝ :=
  ∑ i : Fin n, if i.val < k then cubeCoord x i else 0

theorem lrPeak_nonneg (s : ℝ) (n : ℕ) (x : Cube n) : 0 ≤ lrPeak s n x := by
  cases n with
  | zero => rfl
  | succ n => exact le_max_left _ _

theorem lrPrefixSum_le_peak (s : ℝ) (n : ℕ) (x : Cube n) (k : ℕ) :
    s * lrPrefixSum x k ≤ lrPeak s n x := by
  induction n generalizing k with
  | zero => simp [lrPrefixSum, lrPeak]
  | succ n ih =>
    cases k with
    | zero => simpa [lrPrefixSum] using lrPeak_nonneg s (n+1) x
    | succ k =>
      have he : lrPrefixSum x (k+1) =
          cubeCoord x 0 + lrPrefixSum (fun i : Fin n => x i.succ) k := by
        simp [lrPrefixSum, Fin.sum_univ_succ, cubeCoord]
      rw [he, mul_add]
      exact (add_le_add le_rfl (ih (fun i => x i.succ) k)).trans (le_max_right _ _)

theorem lrPrefixScore_abs {n : ℕ} (x : Cube n) (k : ℕ) :
    |2 * lrPrefixSum x k - lrPrefixSum x n| ≤
      2 * (lrPeak 1 n x + lrPeak (-1) n x) := by
  have hp := lrPrefixSum_le_peak 1 n x k
  have hm := lrPrefixSum_le_peak (-1) n x k
  have tp := lrPrefixSum_le_peak 1 n x n
  have tm := lrPrefixSum_le_peak (-1) n x n
  have h₁ := lrPeak_nonneg 1 n x
  have h₂ := lrPeak_nonneg (-1) n x
  apply abs_le.mpr
  constructor <;> linarith

theorem lrSum_cons (n : ℕ) (F : Cube (n+1) → ℝ) :
    (∑ x : Cube (n+1), F x) =
      ∑ y : Cube n, (F (Fin.cons true y) + F (Fin.cons false y)) := by
  rw [← (blockSplitCube n).sum_comp F, Fintype.sum_prod_type, Fintype.sum_bool,
    Finset.sum_add_distrib]
  change ((∑ y : Cube n, F (Fin.cons _ y)) + ∑ y : Cube n, F (Fin.cons _ y)) = _
  ac_rfl

theorem lrPeak_sq_mass (s : ℝ) (hs : s^2 = 1) (n : ℕ) :
    (∑ x : Cube n, (lrPeak s n x)^2) ≤ (2 : ℝ)^n * n := by
  have clip (t : ℝ) : (max 0 t)^2 ≤ t^2 := by
    rcases le_total 0 t with h | h
    · rw [max_eq_right h]
    · simpa only [max_eq_left h, zero_pow (by decide : 2 ≠ 0)] using sq_nonneg t
  induction n with
  | zero => simp [lrPeak]
  | succ n ih =>
    rw [lrSum_cons]
    calc
      _ ≤ ∑ y : Cube n, (2 * ((lrPeak s n y)^2 + 1)) := by
        apply Finset.sum_le_sum
        intro y _
        simp only [lrPeak, cubeCoord, Fin.cons_zero, Fin.cons_succ, if_true,
          Bool.false_eq_true, if_false, mul_one, mul_neg_one]
        nlinarith only [clip (s + lrPeak s n y), clip (-s + lrPeak s n y), hs]
      _ = 2 * ((∑ y : Cube n, (lrPeak s n y)^2) + (2 : ℝ)^n) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
        simp [Cube, Fintype.card_pi]
      _ ≤ _ := by
        rw [pow_succ, Nat.cast_succ]
        linarith only [ih]

theorem lrPeak_mass (s : ℝ) (hs : s^2 = 1) (n : ℕ) :
    (∑ x : Cube n, lrPeak s n x) ≤ (2 : ℝ)^n * Real.sqrt n := by
  by_cases hn : n = 0
  · subst n
    simp [lrPeak]
  have hr : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero hn)
  have he := Real.sq_sqrt (show (0 : ℝ) ≤ n by positivity)
  have total : (2 * Real.sqrt n) * (∑ x : Cube n, lrPeak s n x) ≤
      (∑ x : Cube n, (lrPeak s n x)^2) + (2 : ℝ)^n * n := by
    calc
      _ ≤ ∑ x : Cube n, ((lrPeak s n x)^2 + (n : ℝ)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro x _
        nlinarith only [sq_nonneg (lrPeak s n x - Real.sqrt n), he]
      _ = _ := by simp [Finset.sum_add_distrib, Cube, Fintype.card_pi]
  apply (mul_le_mul_iff_of_pos_left (show 0 < 2 * Real.sqrt (n : ℝ) by positivity)).mp
  calc
    _ ≤ (2 : ℝ)^n * n + 2^n * n := total.trans (add_le_add (lrPeak_sq_mass s hs n) le_rfl)
    _ = 2 * (2 : ℝ)^n * (Real.sqrt n)^2 := by rw [he]; ring
    _ = _ := by ring

theorem lr_prefix_envelope {n : ℕ} {α : Type*} (A : Cube n → α → ℝ)
    (e : Cube n ≃ Cube n)
    (h : ∀ x t, ∃ k : ℕ, A x t = 2 * lrPrefixSum (e x) k - lrPrefixSum (e x) n) :
    ∃ U : Cube n → ℝ, (∀ x t, |A x t| ≤ U x) ∧
      (∑ x : Cube n, U x) ≤ 4 * ((2 : ℝ)^n * Real.sqrt n) := by
  let B (z : Cube n) := 2 * (lrPeak 1 n z + lrPeak (-1) n z)
  refine ⟨fun x => B (e x), ?_, ?_⟩
  · intro x t
    obtain ⟨k, hk⟩ := h x t
    rw [hk]
    exact lrPrefixScore_abs (e x) k
  · change (∑ x : Cube n, B (e x)) ≤ _
    rw [Equiv.sum_comp e B]
    dsimp only [B]
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    linarith only [lrPeak_mass 1 (by norm_num) n, lrPeak_mass (-1) (by norm_num) n]

def lrActive (a b t : ℝ) : Prop :=
  if a < 0 then ¬ 0 ≤ a*t+b else 0 ≤ a*t+b

theorem lrActive_mono {a b s t : ℝ} (hst : s ≤ t) :
    lrActive a b s → lrActive a b t := by
  by_cases ha : a < 0
  · simp only [lrActive, ha, ite_true]
    intro hs ht
    exact hs (ht.trans (add_le_add (mul_le_mul_of_nonpos_left hst ha.le) le_rfl))
  · simp only [lrActive, ha, ite_false]
    intro hs
    exact hs.trans (add_le_add (mul_le_mul_of_nonneg_left hst (le_of_not_gt ha)) le_rfl)

theorem lr_initial_cut {n : ℕ} (R : Fin n → Prop)
    (h : ∀ i j, i ≤ j → R j → R i) :
    ∃ k : ℕ, ∀ i : Fin n, R i ↔ i.val < k := by
  classical
  by_cases hall : ∀ i, R i
  · exact ⟨n, fun i => iff_of_true (hall i) i.isLt⟩
  obtain ⟨u, hu⟩ := not_forall.mp hall
  let S := Finset.univ.filter fun i => ¬ R i
  have memS (i : Fin n) : i ∈ S ↔ ¬ R i := by simp [S]
  have hn : S.Nonempty := ⟨u, (memS u).mpr hu⟩
  let j := S.min' hn
  have hj : ¬ R j := (memS j).mp (S.min'_mem hn)
  refine ⟨j.val, fun i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
  · by_contra hji
    exact hj (h j i (le_of_not_gt hji) hi)
  · by_contra hni
    have hji : j ≤ i := S.min'_le i ((memS i).mpr hni)
    exact (not_le_of_gt hi) hji

noncomputable def lrOrderBits {n : ℕ} (a : Fin n → ℝ) (p : Fin n ≃ Fin n) :
    Cube n ≃ Cube n where
  toFun x i := if a (p i) < 0 then !(x (p i)) else x (p i)
  invFun y j := if a j < 0 then !(y (p.symm j)) else y (p.symm j)
  left_inv x := by
    funext j
    by_cases h : a j < 0 <;> simp [h]
  right_inv y := by
    funext i
    by_cases h : a (p i) < 0 <;> simp [h]

theorem lr_rank_one_order {n : ℕ} {α : Type*} [Fintype α]
    (a b : Fin n → ℝ) (T : α → ℝ) :
    ∃ e : Cube n ≃ Cube n, ∀ (x : Cube n) (t : α), ∃ k : ℕ,
      (∑ i : Fin n, cubeCoord x i * thresholdSign (a i * T t + b i)) =
        2 * (∑ i : Fin n, if i.val < k then cubeCoord (e x) i else 0) -
        ∑ i : Fin n, cubeCoord (e x) i := by
  classical
  let S (i : Fin n) := Finset.univ.filter fun t : α => ¬ lrActive (a i) (b i) (T t)
  have memS (i : Fin n) (t : α) : t ∈ S i ↔ ¬ lrActive (a i) (b i) (T t) := by
    simp [S]
  have nested (i j : Fin n) (hc : (S i).card ≤ (S j).card) (t : α)
      (hj : lrActive (a j) (b j) (T t)) : lrActive (a i) (b i) (T t) := by
    by_contra hi
    have sub : S j ⊆ S i := by
      intro y hy
      have hyj := (memS j y).mp hy
      have hyt : T y ≤ T t := le_of_not_gt fun h => hyj (lrActive_mono h.le hj)
      exact (memS i y).mpr fun hyi => hi (lrActive_mono hyt hyi)
    have he : S j = S i := Finset.eq_of_subset_of_card_le sub hc
    have ht := (memS i t).mpr hi
    rw [← he] at ht
    exact ((memS j t).mp ht) hj
  let p := Tuple.sort (fun i : Fin n => (S i).card)
  have hp (i j : Fin n) (hij : i ≤ j) : (S (p i)).card ≤ (S (p j)).card :=
    Tuple.monotone_sort (fun i : Fin n => (S i).card) hij
  refine ⟨lrOrderBits a p, fun x t => ?_⟩
  obtain ⟨k, hk⟩ := lr_initial_cut (fun i => lrActive (a (p i)) (b (p i)) (T t))
    (fun i j hij => nested (p i) (p j) (hp i j hij) t)
  refine ⟨k, ?_⟩
  have coord (i : Fin n) :
      cubeCoord x (p i) * thresholdSign (a (p i) * T t + b (p i)) =
        if lrActive (a (p i)) (b (p i)) (T t) then cubeCoord (lrOrderBits a p x) i
        else -cubeCoord (lrOrderBits a p x) i := by
    by_cases ha : a (p i) < 0 <;>
      by_cases hg : 0 ≤ a (p i)*T t + b (p i) <;>
      cases hx : x (p i) <;> norm_num [lrActive, lrOrderBits, cubeCoord, thresholdSign, ha, hg, hx]
  calc
    _ = ∑ i : Fin n, cubeCoord x (p i) * thresholdSign (a (p i) * T t + b (p i)) :=
      (Equiv.sum_comp p (fun j => cubeCoord x j * thresholdSign (a j * T t + b j))).symm
    _ = _ := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [coord, hk i]
      split_ifs <;> ring

theorem lr_rank_one_sensitivity {n : ℕ} (q : Cube n → ℝ)
    (a b m : Fin n → ℝ) (T : Cube n → ℝ)
    (hdiff : ∀ i x, q x - q (flipAt i x) =
      2 * cubeCoord x i * (a i * T x + b i - m i * cubeCoord x i))
    (hflip : ∀ i x, a i * T (flipAt i x) + b i =
      a i * T x + b i - 2*m i*cubeCoord x i) :
    averageSensitivity (fun x => thresholdSign (q x)) ≤ 8 * Real.sqrt n := by
  let A (x y : Cube n) := ∑ i : Fin n, cubeCoord x i * thresholdSign (a i * T y + b i)
  obtain ⟨e, he⟩ := lr_rank_one_order a b T
  have h (x y : Cube n) : ∃ k : ℕ,
      A x y = 2 * lrPrefixSum (e x) k - lrPrefixSum (e x) n := by
    obtain ⟨k, hk⟩ := he x y
    have hlast : lrPrefixSum (e x) n = ∑ i : Fin n, cubeCoord (e x) i :=
      Finset.sum_congr rfl fun i _ => if_pos i.isLt
    refine ⟨k, ?_⟩
    rw [hlast]
    exact hk
  obtain ⟨U, hU, hmass⟩ := lr_prefix_envelope A e h
  apply (lr_width_bound q (fun i x => a i * T x + b i) m U hdiff hflip hU).trans
  apply (div_le_iff₀ (by positivity : 0 < (2 : ℝ)^n)).mpr
  linarith only [hmass]

noncomputable def lrLin {n : ℕ} (a : Fin n → ℝ) (x : Cube n) : ℝ :=
  ∑ j, a j * cubeCoord x j

theorem lr_coord_sub {n : ℕ} (i j : Fin n) (x : Cube n) :
    cubeCoord x j - cubeCoord (flipAt i x) j =
      if j = i then 2 * cubeCoord x i else 0 := by
  by_cases h : j = i
  · subst j
    cases hx : x i <;> norm_num [cubeCoord, flipAt, hx]
  · simp [cubeCoord, flipAt, h]

theorem lrLin_flip {n : ℕ} (a : Fin n → ℝ) (i : Fin n) (x : Cube n) :
    lrLin a x - lrLin a (flipAt i x) = 2 * cubeCoord x i * a i := by
  simp only [lrLin, ← Finset.sum_sub_distrib, ← mul_sub, lr_coord_sub]
  simp [mul_ite] <;> ring

theorem lrLin_flipped {n : ℕ} (a : Fin n → ℝ) (i : Fin n) (x : Cube n) :
    lrLin a (flipAt i x) = lrLin a x - 2 * cubeCoord x i * a i := by
  linarith only [lrLin_flip a i x]

theorem lr_square_affine {n : ℕ} (u b : Fin n → ℝ) (w c : ℝ) :
    averageSensitivity (fun x => thresholdSign (w * (lrLin u x)^2 + lrLin b x + c)) ≤
      8 * Real.sqrt n := by
  apply lr_rank_one_sensitivity _ (fun i => 2*w*u i) b (fun i => 2*w*(u i)^2) (lrLin u)
  · intro i x
    simp only [lrLin_flipped] <;> ring
  · intro i x
    simp only [lrLin_flipped] <;> ring

def lrJoin {n m : ℕ} (p : (Fin n ⊕ Fin m) ≃ Fin (n+m))
    (x : Cube n) (y : Cube m) : Cube (n+m) :=
  fun i => Sum.elim x y (p.symm i)

def lrJoinEquiv {n m : ℕ} (p : (Fin n ⊕ Fin m) ≃ Fin (n+m)) :
    Cube n × Cube m ≃ Cube (n+m) where
  toFun v := lrJoin p v.1 v.2
  invFun z := (fun i => z (p (.inl i)), fun j => z (p (.inr j)))
  left_inv := by
    rintro ⟨x,y⟩
    simp [lrJoin]
  right_inv := by
    intro z
    funext i
    obtain ⟨j,rfl⟩ := p.surjective i
    cases j <;> simp [lrJoin]

theorem lrJoin_flip_left {n m : ℕ} (p : (Fin n ⊕ Fin m) ≃ Fin (n+m))
    (x : Cube n) (y : Cube m) (i : Fin n) :
    flipAt (p (.inl i)) (lrJoin p x y) = lrJoin p (flipAt i x) y := by
  funext k
  obtain ⟨j,rfl⟩ := p.surjective k
  cases j with
  | inl j =>
    by_cases h : j = i
    · subst j
      simp [flipAt, lrJoin]
    · have hp : p (.inl j) ≠ p (.inl i) := by simpa using h
      simp [flipAt, lrJoin, hp, h]
  | inr j =>
    have hp : p (.inr j) ≠ p (.inl i) := by simp
    simp [flipAt, lrJoin, hp]

theorem lrJoin_flip_right {n m : ℕ} (p : (Fin n ⊕ Fin m) ≃ Fin (n+m))
    (x : Cube n) (y : Cube m) (i : Fin m) :
    flipAt (p (.inr i)) (lrJoin p x y) = lrJoin p x (flipAt i y) := by
  funext k
  obtain ⟨j,rfl⟩ := p.surjective k
  cases j with
  | inl j =>
    have hp : p (.inl j) ≠ p (.inr i) := by simp
    simp [flipAt, lrJoin, hp]
  | inr j =>
    by_cases h : j = i
    · subst j
      simp [flipAt, lrJoin]
    · have hp : p (.inr j) ≠ p (.inr i) := by simpa using h
      simp [flipAt, lrJoin, hp, h]

noncomputable def lrEdge {n : ℕ} (f : Cube n → ℝ) (i : Fin n) (x : Cube n) : ℝ :=
  if f x ≠ f (flipAt i x) then 1 else 0

theorem lr_total {n : ℕ} (f : Cube n → ℝ) :
    (2 : ℝ)^n * averageSensitivity f = ∑ x : Cube n, ∑ i : Fin n, lrEdge f i x := by
  classical
  calc
    _ = ∑ i : Fin n, ((sensitiveVertices f i).card : ℝ) := by
      unfold averageSensitivity
      rw [← Finset.sum_div]
      field_simp
    _ = ∑ i : Fin n, ∑ x : Cube n, lrEdge f i x := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [lrEdge, ← Finset.sum_filter]
      simp [sensitiveVertices]
    _ = _ := Finset.sum_comm

theorem lr_split_transfer {n m : ℕ} (p : (Fin n ⊕ Fin m) ≃ Fin (n+m))
    (f : Cube (n+m) → ℝ) (A B : ℝ)
    (hl : ∀ y, averageSensitivity (fun x => f (lrJoin p x y)) ≤ A)
    (hr : ∀ x, averageSensitivity (fun y => f (lrJoin p x y)) ≤ B) :
    averageSensitivity f ≤ A+B := by
  classical
  let L (x : Cube n) (y : Cube m) := ∑ i : Fin n, lrEdge (fun z => f (lrJoin p z y)) i x
  let R (x : Cube n) (y : Cube m) := ∑ j : Fin m, lrEdge (fun z => f (lrJoin p x z)) j y
  have cell (x : Cube n) (y : Cube m) :
      (∑ i : Fin (n+m), lrEdge f i (lrJoin p x y)) = L x y + R x y := by
    rw [← Equiv.sum_comp p (fun i => lrEdge f i (lrJoin p x y)), Fintype.sum_sum_type]
    simp only [L, R, lrEdge, lrJoin_flip_left, lrJoin_flip_right]
  have hL (y : Cube m) : (∑ x : Cube n, L x y) ≤ (2 : ℝ)^n * A := by
    calc
      _ = (2 : ℝ)^n * averageSensitivity (fun z => f (lrJoin p z y)) := (lr_total _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (hl y) (by positivity)
  have hR (x : Cube n) : (∑ y : Cube m, R x y) ≤ (2 : ℝ)^m * B := by
    calc
      _ = (2 : ℝ)^m * averageSensitivity (fun z => f (lrJoin p x z)) := (lr_total _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (hr x) (by positivity)
  apply (mul_le_mul_iff_of_pos_left (show 0 < (2 : ℝ)^(n+m) by positivity)).mp
  rw [lr_total, ← Equiv.sum_comp (lrJoinEquiv p) (fun z => ∑ i, lrEdge f i z),
    Fintype.sum_prod_type]
  change (∑ x : Cube n, ∑ y : Cube m, ∑ i, lrEdge f i (lrJoin p x y)) ≤ _
  simp_rw [cell, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  calc
    _ ≤ (∑ _y : Cube m, (2 : ℝ)^n * A) + ∑ _x : Cube n, (2 : ℝ)^m * B :=
      add_le_add (Finset.sum_le_sum (fun y _ => hL y)) (Finset.sum_le_sum (fun x _ => hR x))
    _ = _ := by simp [Cube, Fintype.card_pi, pow_add] <;> ring

theorem lr_cross_swap {n m : ℕ} (N : Fin n → Fin m → ℝ) (x : Cube n) (y : Cube m) :
    lrLin (fun i => lrLin (N i) y) x =
      lrLin (fun j => lrLin (fun i => N i j) x) y := by
  simp only [lrLin, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem lr_two_block_quadratic {n m : ℕ} (p : (Fin n ⊕ Fin m) ≃ Fin (n+m))
    (N : Fin n → Fin m → ℝ) (u : Fin n → ℝ) (v : Fin m → ℝ) (a b c : ℝ)
    (f : Cube (n+m) → ℝ)
    (hf : ∀ x y, f (lrJoin p x y) = thresholdSign
      (a * (lrLin u x)^2 + lrLin (fun i => lrLin (N i) y) x + b * (lrLin v y)^2 + c)) :
    averageSensitivity f ≤ 8 * Real.sqrt n + 8 * Real.sqrt m := by
  apply lr_split_transfer p f
  · intro y
    have he : (fun x => f (lrJoin p x y)) =
        fun x => thresholdSign (a * (lrLin u x)^2 + lrLin (fun i => lrLin (N i) y) x +
          (b * (lrLin v y)^2 + c)) := by
      funext x
      rw [hf, add_assoc (a * (lrLin u x)^2 + lrLin (fun i => lrLin (N i) y) x)]
    rw [he]
    exact lr_square_affine _ _ _ _
  · intro x
    have he : (fun y => f (lrJoin p x y)) =
        fun y => thresholdSign (b * (lrLin v y)^2 + lrLin (fun j => lrLin (fun i => N i j) x) y +
          (a * (lrLin u x)^2 + c)) := by
      funext y
      rw [hf, lr_cross_swap N x y]
      apply congrArg thresholdSign
      ring
    rw [he]
    exact lr_square_affine _ _ _ _
```
