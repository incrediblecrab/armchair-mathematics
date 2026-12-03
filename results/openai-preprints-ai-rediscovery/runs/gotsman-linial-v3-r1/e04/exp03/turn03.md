```lean
namespace PencilInfluence

def orient {n : ℕ} (e : Cube n) : Cube n ≃ Cube n where
  toFun x i := if e i then x i else !(x i)
  invFun x i := if e i then x i else !(x i)
  left_inv x := by funext i; cases h : e i <;> simp [h]
  right_inv x := by funext i; cases h : e i <;> simp [h]

def spin {n : ℕ} (e x : Cube n) (i : Fin n) : ℝ :=
  cubeCoord (orient e x) i

theorem spin_eq {n : ℕ} (e x : Cube n) (i : Fin n) :
    spin e x i = if x i = e i then 1 else -1 := by
  change (if (if e i then x i else !(x i)) then (1 : ℝ) else -1) = _
  cases e i <;> cases x i <;> rfl

theorem flip_twice {n : ℕ} (i : Fin n) (x : Cube n) :
    flipAt i (flipAt i x) = x := by
  funext j
  by_cases h : j = i
  · subst j; simp [flipAt]
  · simp [flipAt, h]

def flipEquiv {n : ℕ} (i : Fin n) : Cube n ≃ Cube n where
  toFun := flipAt i
  invFun := flipAt i
  left_inv := flip_twice i
  right_inv := flip_twice i

theorem spin_flip {n : ℕ} (e x : Cube n) (i : Fin n) :
    spin e (flipAt i x) i = -spin e x i := by
  simp only [spin_eq, flipAt, Function.update_self]
  cases x i <;> cases e i <;> norm_num

theorem absSum {n : ℕ} (e : Cube n) :
    (∑ x : Cube n, |∑ i : Fin n, spin e x i|) ≤
      (2 : ℝ)^n * Real.sqrt (n : ℝ) := by
  classical
  let S := fun x : Cube n => ∑ i : Fin n, cubeCoord x i
  change (∑ x : Cube n, |S (orient e x)|) ≤ _
  rw [(orient e).sum_comp (fun x => |S x|)]
  by_cases hn : n = 0
  · subst n; simp [S]
  have hm : (∑ x : Cube n, (S x)^2) / (2 : ℝ)^n = n := by
    simpa [S, blockMoment] using (block_even_moments n).1 (0 : ℝ)
  have hs := (div_eq_iff (by positivity : (2 : ℝ)^n ≠ 0)).mp hm
  have hc : (∑ _x : Cube n, (n : ℝ)) = (2 : ℝ)^n * n := by
    simp [Cube, nsmul_eq_mul]
  have hr : 0 < Real.sqrt (n : ℝ) :=
    Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero hn)
  have hr2 := Real.sq_sqrt (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  have bound (x : Cube n) : |S x| * (2 * Real.sqrt n) ≤ (S x)^2 + n := by
    nlinarith only [sq_nonneg (|S x| - Real.sqrt n), sq_abs (S x), hr2]
  apply (mul_le_mul_iff_of_pos_right (show 0 < 2 * Real.sqrt (n : ℝ) by positivity)).mp
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ x : Cube n, ((S x)^2 + n) := Finset.sum_le_sum fun x _ => bound x
    _ = _ := by
      rw [Finset.sum_add_distrib, hs, hc, show (2 : ℝ)^n * Real.sqrt n *
        (2 * Real.sqrt n) = (2 : ℝ)^n * (Real.sqrt n)^2 * 2 by ring, hr2]
      ring

theorem monotoneLabel {n L : ℕ} (e : Cube n) (f : Cube n → ℝ) (g : Cube n → ℕ)
    (hL : ∀ x, g x ≤ L)
    (hup : ∀ x i, x i = e i → g (flipAt i x) ≤ g x)
    (hjump : ∀ x i, f x ≠ f (flipAt i x) → g x ≠ g (flipAt i x)) :
    averageSensitivity f ≤ (L : ℝ) * Real.sqrt n := by
  classical
  let v := fun x : Cube n => (g x : ℝ) - (L : ℝ)/2
  let cut := fun (x : Cube n) (i : Fin n) =>
    if f x ≠ f (flipAt i x) then (1 : ℝ) else 0
  have card (i : Fin n) : ((sensitiveVertices f i).card : ℝ) = ∑ x, cut x i := by
    dsimp only [cut]
    rw [← Finset.sum_filter]
    simp [sensitiveVertices]
  have up (x : Cube n) (i : Fin n) (hx : x i = e i) :
      cut x i ≤ v x - v (flipAt i x) := by
    have hm := hup x i hx
    dsimp only [v, cut]
    split_ifs with h
    · have hne := hjump x i h
      have ha : g (flipAt i x) + 1 ≤ g x := by omega
      have hr : (g (flipAt i x) : ℝ) + 1 ≤ (g x : ℝ) := by exact_mod_cast ha
      linarith only [hr]
    · have hr : (g (flipAt i x) : ℝ) ≤ (g x : ℝ) := by exact_mod_cast hm
      linarith only [hr]
  have edge (x : Cube n) (i : Fin n) :
      cut x i ≤ spin e x i * (v x - v (flipAt i x)) := by
    rw [spin_eq]
    by_cases hx : x i = e i
    · rw [if_pos hx, one_mul]
      exact up x i hx
    · rw [if_neg hx, neg_one_mul, neg_sub]
      have hy : (flipAt i x) i = e i := by
        simp only [flipAt, Function.update_self]
        cases ha : x i <;> cases hb : e i <;> simp_all
      have hh := up (flipAt i x) i hy
      simpa only [cut, flip_twice, ne_comm] using hh
  have pair (i : Fin n) : (∑ x : Cube n, spin e x i * v (flipAt i x)) =
      -(∑ x : Cube n, spin e x i * v x) := by
    have h := (flipEquiv i).sum_comp (fun x => spin e x i * v x)
    change (∑ x : Cube n, spin e (flipAt i x) i * v (flipAt i x)) = _ at h
    simp only [spin_flip, neg_mul, Finset.sum_neg_distrib] at h
    linarith only [h]
  have hv (x : Cube n) : |2 * v x| ≤ (L : ℝ) := by
    have hl : (g x : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL x
    have hz : (0 : ℝ) ≤ (g x : ℝ) := by positivity
    dsimp only [v]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [averageSensitivity, ← Finset.sum_div,
    div_le_iff₀ (show 0 < (2 : ℝ)^n by positivity)]
  calc
    _ = ∑ i : Fin n, ∑ x : Cube n, cut x i := by simp_rw [card]
    _ ≤ ∑ i : Fin n, ∑ x : Cube n, spin e x i * (v x - v (flipAt i x)) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun x _ => edge x i
    _ = ∑ i : Fin n, ∑ x : Cube n, (2*v x) * spin e x i := by
      apply Finset.sum_congr rfl
      intro i _
      calc
        _ = 2 * ∑ x : Cube n, spin e x i * v x := by
          simp_rw [mul_sub]
          rw [Finset.sum_sub_distrib, pair]
          ring
        _ = _ := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x _
          ring
    _ = ∑ x : Cube n, (2*v x) * ∑ i : Fin n, spin e x i := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ ≤ ∑ x : Cube n, (L : ℝ) * |∑ i : Fin n, spin e x i| := by
      apply Finset.sum_le_sum
      intro x _
      exact (le_abs_self _).trans ((abs_mul _ _).le.trans
        (mul_le_mul_of_nonneg_right (hv x) (abs_nonneg _)))
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      calc
        _ ≤ (L : ℝ) * ((2 : ℝ)^n * Real.sqrt n) :=
          mul_le_mul_of_nonneg_left (absSum e) (Nat.cast_nonneg L)
        _ = _ := by ring

def inertiaLabel (a b : ℕ) : ℕ := min b (2 * ((a+1)/2))

theorem inertiaLabel_mono {a b a' b' : ℕ} (ha : a ≤ a') (hb : b ≤ b') :
    inertiaLabel a b ≤ inertiaLabel a' b' := by
  unfold inertiaLabel
  omega

theorem inertiaLabel_parity {a b : ℕ} (hab : a ≤ b) :
    inertiaLabel a b % 2 = 1 ↔ a = b ∧ a % 2 = 1 := by
  unfold inertiaLabel
  omega

theorem inertiaBound {n d : ℕ} (e : Cube n) (f : Cube n → ℝ)
    (a b : Cube n → ℕ) (hab : ∀ x, a x ≤ b x) (hbd : ∀ x, b x ≤ d)
    (ha : ∀ x i, x i = e i → a (flipAt i x) ≤ a x)
    (hb : ∀ x i, x i = e i → b (flipAt i x) ≤ b x)
    (hf : ∀ x, f x = if a x = b x ∧ a x % 2 = 1 then (-1 : ℝ) else 1) :
    averageSensitivity f ≤ (d : ℝ) * Real.sqrt n := by
  apply monotoneLabel e f (fun x => inertiaLabel (a x) (b x))
  · intro x
    exact (min_le_left _ _).trans (hbd x)
  · intro x i h
    exact inertiaLabel_mono (ha x i h) (hb x i h)
  · intro x i hne heq
    apply hne
    have hh : (a x = b x ∧ a x % 2 = 1) ↔
        (a (flipAt i x) = b (flipAt i x) ∧ a (flipAt i x) % 2 = 1) := by
      rw [← inertiaLabel_parity (hab x), ← inertiaLabel_parity (hab (flipAt i x)), heq]
    simp only [hf x, hf (flipAt i x), hh]

theorem productSigns {ι : Type*} (s : Finset ι) (v : ι → ℝ) :
    let a := (s.filter fun j => v j < 0).card
    let b := (s.filter fun j => v j ≤ 0).card
    ((∏ j ∈ s, v j) < 0 ↔ a = b ∧ a % 2 = 1) ∧
    (0 < (∏ j ∈ s, v j) ↔ a = b ∧ a % 2 = 0) := by
  classical
  dsimp only
  induction s using Finset.induction_on with
  | empty => norm_num
  | @insert j s hj ih =>
    have hja : j ∉ s.filter (fun k => v k < 0) := fun h => hj (Finset.mem_filter.mp h).1
    have hjb : j ∉ s.filter (fun k => v k ≤ 0) := fun h => hj (Finset.mem_filter.mp h).1
    have hab : (s.filter fun k => v k < 0).card ≤ (s.filter fun k => v k ≤ 0).card := by
      apply Finset.card_le_card
      intro k hk
      obtain ⟨hk, h⟩ := Finset.mem_filter.mp hk
      exact Finset.mem_filter.mpr ⟨hk, h.le⟩
    obtain ⟨ihn, ihp⟩ := ih
    rcases lt_trichotomy (v j) 0 with h|h|h
    · simp only [Finset.prod_insert hj, Finset.filter_insert, h, h.le, if_true,
        Finset.card_insert_of_notMem hja, Finset.card_insert_of_notMem hjb,
        mul_neg_iff, mul_pos_iff, not_lt.mpr h.le, false_and, true_and, false_or, or_false,
        ihn, ihp]
      omega
    · simp only [Finset.prod_insert hj, Finset.filter_insert, h, lt_self_iff_false,
        le_refl, if_true, if_false, Finset.card_insert_of_notMem hjb, zero_mul]
      omega
    · simp [Finset.prod_insert hj, Finset.filter_insert, not_le.mpr h, not_lt.mpr h.le,
        mul_neg_iff, mul_pos_iff, h, ihn, ihp]

theorem productBound {n d : ℕ} (e : Cube n) (v : Cube n → Fin d → ℝ)
    (hv : ∀ x i, x i = e i → ∀ j, v x j ≤ v (flipAt i x) j) :
    averageSensitivity (fun x => thresholdSign (∏ j, v x j)) ≤ (d : ℝ) * Real.sqrt n := by
  classical
  let a := fun x => (Finset.univ.filter fun j => v x j < 0).card
  let b := fun x => (Finset.univ.filter fun j => v x j ≤ 0).card
  apply inertiaBound e _ a b
  · intro x
    apply Finset.card_le_card
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.le⟩
  · intro x
    exact (Finset.card_filter_le _ _).trans (by simp)
  · intro x i h
    apply Finset.card_le_card
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_lt (hv x i h j)
      (Finset.mem_filter.mp hj).2⟩
  · intro x i h
    apply Finset.card_le_card
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hv x i h j).trans
      (Finset.mem_filter.mp hj).2⟩
  · intro x
    have hh : (∏ j, v x j) < 0 ↔ a x = b x ∧ a x % 2 = 1 :=
      (productSigns Finset.univ (v x)).1
    by_cases h : (∏ j, v x j) < 0
    · simp [thresholdSign, not_le.mpr h, hh.mp h]
    · have h' := mt hh.mpr h
      simp [thresholdSign, le_of_not_gt h, h']

end PencilInfluence

#check Matrix.IsHermitian.det_eq_prod_eigenvalues
#check Matrix.IsHermitian.eigenvalues₀
#check Matrix.IsHermitian.eigenvectorBasis
#check Matrix.IsHermitian.eigenvalues_eq
#check Matrix.PosSemidef
#check Matrix.posSemidef_iff_dotProduct_mulVec
#check Matrix.IsHermitian.eigenvalues₀_antitone
#find Matrix.PosSemidef (_ - _) → _
```
