```lean
namespace SwitchedBlock

def spin (b : Bool) : ℤ := if b then -1 else 1

def wal (v : ℕ) (x : Fin 8) : ℤ :=
  ∏ j : Fin 3, spin (v.testBit j.val && x.val.testBit j.val)

def slope (g : Fin 8 → ℤ) (i : Fin 4) : ℤ :=
  ∑ x, g x * wal (i.val+1) x

private def pool : List (Fin 8 → ℤ) :=
  ([1,2,3,4] : List ℕ).map (fun i x => 2 * wal i x) ++ (do
    let (i,j) ← ([(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)] : List (ℕ × ℕ))
    let (k,l) ← ([(5,6),(5,7),(6,7)] : List (ℕ × ℕ))
    let s ← ([1,-1] : List ℤ)
    let t ← ([1,-1] : List ℤ)
    pure (fun x => wal i x + wal j x + s * wal k x + t * wal l x))

private abbrev Valid (g : Fin 8 → ℤ) : Prop :=
  (∑ x, g x) = 0 ∧ (∑ x, (g x)^2) = 32 ∧
  (∀ i, 0 ≤ slope g i) ∧ (∑ i, slope g i) = 16

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem valid_pool : pool.all (fun g => decide (Valid g)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem separates : ∀ h : Fin 8 → Bool,
    pool.any (fun g => decide ((∑ x, g x * spin (h x)) ≤ 0)) = true := by
  decide +kernel

/-- The characters with masks 1,2,3 realize three signs of fixed product +1.
Mask 4 is an independent fourth sign. For every two target levels ±t and
arbitrary shift z, their mean squared miss is at least the least weight squared. -/
theorem three_one_loss (z t d : ℝ) (a : Fin 4 → ℝ) (ht : 0 ≤ t) (hd : 0 ≤ d)
    (ha : ∀ i, d ≤ a i) :
    8*d^2 ≤ ∑ x : Fin 8,
      (|z + ∑ i : Fin 4, a i * (wal (i.val+1) x : ℝ)| - t)^2 := by
  classical
  let F (x : Fin 8) := z + ∑ i : Fin 4, a i * (wal (i.val+1) x : ℝ)
  let h (x : Fin 8) := decide (F x < 0)
  obtain ⟨g, hg, hp⟩ := List.any_eq_true.mp (separates h)
  have hg' : Valid g := of_decide_eq_true (List.all_eq_true.mp valid_pool g hg)
  have hp' : (∑ x, g x * spin (h x)) ≤ 0 := of_decide_eq_true hp
  obtain ⟨g0, gn, gp, gm⟩ := hg'
  let G (x : Fin 8) : ℝ := g x
  let b (i : Fin 4) : ℝ := slope g i
  have zero : ∑ x, G x = 0 := by dsimp [G]; exact_mod_cast g0
  have norm : ∑ x, (G x)^2 = 32 := by dsimp [G]; exact_mod_cast gn
  have mass : ∑ i, b i = 16 := by dsimp [b]; exact_mod_cast gm
  have pos (i : Fin 4) : 0 ≤ b i := by dsimp [b]; exact_mod_cast gp i
  have corr : ∑ x, G x * (spin (h x) : ℝ) ≤ 0 := by dsimp [G]; exact_mod_cast hp'
  have evalSlope (i : Fin 4) :
      ∑ x, G x * (wal (i.val+1) x : ℝ) = b i := by
    simp [G, b, slope]
  have dotF : ∑ x, G x * F x = ∑ i, a i * b i := by
    change (∑ x, G x * (z + ∑ i : Fin 4, a i * (wal (i.val+1) x : ℝ))) = _
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, zero, zero_mul,
      zero_add, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [← evalSlope, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    ring
  have lower : 16*d ≤ ∑ i, a i * b i := by
    calc
      16*d = ∑ i, d * b i := by rw [← Finset.mul_sum, mass]; ring
      _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (ha i) (pos i)
  let U (x : Fin 8) := F x - t * (spin (h x) : ℝ)
  have dotU : 16*d ≤ ∑ x, G x * U x := by
    have eq : ∑ x, G x * U x =
        (∑ x, G x * F x) - t * ∑ x, G x * (spin (h x) : ℝ) := by
      simp only [U, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum,
        mul_left_comm (G _) t]
    rw [eq, dotF]
    linarith only [lower, mul_nonpos_of_nonneg_of_nonpos ht corr]
  have H : 0 ≤ ∑ x, ((4*(U x)^2 - (4*d)*(G x*U x)) + d^2*(G x)^2) := by
    apply Finset.sum_nonneg
    intro x _
    nlinarith only [sq_nonneg (2*U x - d*G x)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, norm] at H
  have square (x : Fin 8) : (U x)^2 = (|F x|-t)^2 := by
    by_cases hx : F x < 0
    · simp [U, h, spin, hx, abs_of_neg hx]
      <;> ring
    · simp [U, h, spin, hx, abs_of_nonneg (le_of_not_gt hx)]
  change 8*d^2 ≤ ∑ x, (|F x|-t)^2
  simp only [← square]
  nlinarith only [H, mul_le_mul_of_nonneg_left dotU hd]

end SwitchedBlock
```
