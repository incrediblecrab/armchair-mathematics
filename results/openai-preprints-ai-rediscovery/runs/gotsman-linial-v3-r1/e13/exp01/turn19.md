```lean
def dyRCoeff (a : ℕ → ℝ) : (h : ℕ) → Cube h → Cube h → ℝ
  | 0, _, _ => 0
  | h+1, x, y => if x 0 = y 0 then
      dyRCoeff a h (fun i => x i.succ) (fun i => y i.succ) else a h

private theorem dyRCons (a : ℕ → ℝ) (h : ℕ) (s t : Bool) (x y : Cube h) :
    dyRCoeff a (h+1) (Fin.cons s x) (Fin.cons t y) =
      if s = t then dyRCoeff a h x y else a h := by
  simp [dyRCoeff]

def dyRSnoc : (h : ℕ) → (Cube h × Bool) ≃ Cube (h+1)
  | 0 => (Equiv.prodComm _ _).trans (blockSplitCube 0)
  | h+1 =>
    (Equiv.prodCongr (blockSplitCube h).symm (Equiv.refl Bool)).trans
      ((Equiv.prodAssoc Bool (Cube h) Bool).trans
        ((Equiv.prodCongr (Equiv.refl Bool) (dyRSnoc h)).trans (blockSplitCube (h+1))))

private theorem dyRSnocSucc (h : ℕ) (x : Cube (h+1)) (s : Bool) :
    dyRSnoc (h+1) (x,s) =
      Fin.cons (x 0) (dyRSnoc h ((fun i => x i.succ),s)) := rfl

theorem dyRSnocCoeff (a : ℕ → ℝ) (s : Bool) (h : ℕ) (x y : Cube h) :
    dyRCoeff a (h+1) (dyRSnoc h (x,s)) (dyRSnoc h (y,s)) =
      dyRCoeff (fun i => a (i+1)) h x y := by
  induction h with
  | zero =>
    change dyRCoeff a 1 (Fin.cons s x) (Fin.cons s y) = 0
    simp [dyRCoeff]
  | succ h ih =>
    rw [dyRSnocSucc, dyRSnocSucc, dyRCons, ih]
    rfl

def dyRPerm (h : ℕ) : Equiv.Perm (Cube (h+1)) :=
  (blockSplitCube h).symm.trans ((Equiv.prodComm _ _).trans (dyRSnoc h))

private theorem dyRPermCons (h : ℕ) (s : Bool) (x : Cube h) :
    dyRPerm h (Fin.cons s x) = dyRSnoc h (x,s) := by
  change dyRSnoc h ((Equiv.prodComm Bool (Cube h))
    ((blockSplitCube h).symm ((blockSplitCube h) (s,x)))) = dyRSnoc h (x,s)
  rw [Equiv.symm_apply_apply]

private theorem dyRSplitSum (h : ℕ) (F : Cube (h+1) → ℝ) :
    (∑ y, F y) = (∑ y : Cube h, F (Fin.cons true y)) +
      ∑ y : Cube h, F (Fin.cons false y) := by
  rw [← (blockSplitCube h).sum_comp F, Fintype.sum_prod_type]
  exact Fintype.sum_bool _

theorem dyRShellDist (a b : ℕ → ℝ) (h : ℕ) (x : Cube h) :
    (∑ y, (dyRCoeff a h x y - dyRCoeff b h x y)^2) =
      ∑ i ∈ Finset.range h, (2 : ℝ)^i * (a i-b i)^2 := by
  induction h with
  | zero => simp [dyRCoeff]
  | succ h ih =>
    rw [dyRSplitSum, Finset.sum_range_succ]
    cases hx : x 0 <;>
      simp [dyRCoeff, hx, ih, Cube, Fintype.card_pi, add_comm]

theorem dyRRowLoss (a : ℕ → ℝ) (h : ℕ) (s : Bool) (x : Cube h) :
    (∑ i ∈ Finset.range h, (2 : ℝ)^i * (a i-a (i+1))^2) ≤
      ∑ y, (dyRCoeff a (h+1) (Fin.cons s x) y -
        dyRCoeff a (h+1) (dyRPerm h (Fin.cons s x)) (dyRPerm h y))^2 := by
  let F (y : Cube (h+1)) := (dyRCoeff a (h+1) (Fin.cons s x) y -
        dyRCoeff a (h+1) (dyRPerm h (Fin.cons s x)) (dyRPerm h y))^2
  have he : (∑ y : Cube h, F (Fin.cons s y)) =
      ∑ i ∈ Finset.range h, (2 : ℝ)^i * (a i-a (i+1))^2 := by
    simpa only [F, dyRCons, if_true, dyRPermCons, dyRSnocCoeff] using
      dyRShellDist a (fun i => a (i+1)) h x
  have hn (t : Bool) : 0 ≤ ∑ y : Cube h, F (Fin.cons t y) :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  change _ ≤ ∑ y, F y
  rw [dyRSplitSum, ← he]
  cases s <;> linarith only [hn true, hn false]

noncomputable def dyRWeight (σ : ℕ → ℝ) (i : ℕ) : ℝ :=
  σ i / (2 : ℝ)^(i/2)

private theorem dyROddJump (σ : ℕ → ℝ) (hs : ∀ i, σ i = 1 ∨ σ i = -1)
    (k : ℕ) :
    (1/2 : ℝ) ≤ (2 : ℝ)^(2*k+1) *
      (dyRWeight σ (2*k+1) - dyRWeight σ (2*k+2))^2 := by
  let t : ℝ := 2^k
  have ht : t ≠ 0 := by dsimp [t]; positivity
  have hp : (2 : ℝ)^(2*k) = t^2 := by
    rw [Nat.mul_comm 2 k, pow_mul]
  have he : (2 : ℝ)^(2*k+1) * (dyRWeight σ (2*k+1) - dyRWeight σ (2*k+2))^2 =
      (2*σ (2*k+1) - σ (2*k+2))^2 / 2 := by
    simp only [dyRWeight, show (2*k+1)/2 = k by omega,
      show (2*k+2)/2 = k+1 by omega, pow_add, hp]
    change t^2 * 2^1 * (σ (2*k+1)/t - σ (2*k+2)/(t*2^1))^2 = _
    field_simp [ht] <;> ring
  rw [he]
  rcases hs (2*k+1) with ha | ha <;> rcases hs (2*k+2) with hb | hb <;>
    norm_num [ha,hb]

-- The permutation is fixed before the signs are chosen. Half the sum
-- over all rows is the variance of the induced quadratic energy jump.
theorem dyRUniformRowLoss (σ : ℕ → ℝ) (hs : ∀ i, σ i = 1 ∨ σ i = -1)
    (h : ℕ) (x : Cube (h+1)) :
    ((h/2 : ℕ) : ℝ)/2 ≤
      ∑ y, (dyRCoeff (dyRWeight σ) (h+1) x y -
        dyRCoeff (dyRWeight σ) (h+1) (dyRPerm h x) (dyRPerm h y))^2 := by
  let f (i : ℕ) := (2 : ℝ)^i * (dyRWeight σ i - dyRWeight σ (i+1))^2
  have hn (i : ℕ) : 0 ≤ f i := by dsimp only [f]; positivity
  have paired (k : ℕ) : (k : ℝ)/2 ≤ ∑ i ∈ Finset.range (2*k), f i := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 2*(k+1) = ((2*k)+1)+1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ, Nat.cast_succ]
      have ho : (1/2 : ℝ) ≤ f (2*k+1) := dyROddJump σ hs k
      linarith only [ih, ho, hn (2*k)]
  obtain ⟨⟨s,z⟩, rfl⟩ := (blockSplitCube h).surjective x
  calc
    _ ≤ _ := paired (h/2)
    _ ≤ ∑ i ∈ Finset.range h, f i :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (show 2*(h/2) ≤ h by omega)) (fun i _ _ => hn i)
    _ ≤ _ := dyRRowLoss (dyRWeight σ) h s z
```
