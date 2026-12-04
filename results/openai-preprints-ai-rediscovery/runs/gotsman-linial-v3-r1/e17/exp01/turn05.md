```lean
def psSize : (n : ℕ) → Cube n → ℕ
  | 0, _ => 0
  | n+1, s => (if s 0 then 1 else 0) + psSize n (fun i => s i.succ)

noncomputable def psCoeff : (n : ℕ) → (Cube n → ℝ) → Cube n → ℝ
  | 0, f, _ => f (fun i => Fin.elim0 i)
  | n+1, f, s =>
    let a := psCoeff n (fun x => f (Fin.cons true x)) (fun i => s i.succ)
    let b := psCoeff n (fun x => f (Fin.cons false x)) (fun i => s i.succ)
    if s 0 then (a-b)/2 else (a+b)/2

noncomputable def psTail {n : ℕ} (f : Cube n → ℝ) (k : ℕ) : ℝ :=
  ∑ s : Cube n, if k ≤ psSize n s then (psCoeff n f s)^2 else 0

def psJoin (m : ℕ) : (d : ℕ) → Cube d → Cube m → Cube (m+d)
  | 0, _, y => y
  | d+1, z, y => Fin.cons (z 0) (psJoin m d (fun i => z i.succ) y)

private theorem psHeadSum {n : ℕ} (F : Cube (n+1) → ℝ) :
    (∑ x, F x) =
      (∑ x : Cube n, F (Fin.cons true x)) + ∑ x : Cube n, F (Fin.cons false x) := by
  rw [← (blockSplitCube n).sum_comp F, Fintype.sum_prod_type]
  change (∑ b : Bool, ∑ x : Cube n, F (Fin.cons b x)) = _
  rw [Fintype.sum_bool]

private theorem psPairCut (k j : ℕ) (a b : ℝ) :
    2 * ((if k+1 ≤ 1+j then ((a-b)/2)^2 else 0) +
         (if k+1 ≤ j then ((a+b)/2)^2 else 0)) ≤
      (if k ≤ j then a^2 else 0) + (if k ≤ j then b^2 else 0) := by
  by_cases hk : k ≤ j
  · have h₁ : k+1 ≤ 1+j := by omega
    simp only [hk, h₁, if_true]
    split <;> nlinarith only [sq_nonneg (a+b)]
  · have h₁ : ¬k+1 ≤ 1+j := by omega
    have h₂ : ¬k+1 ≤ j := by omega
    simp [hk, h₁, h₂]

theorem psPeel {n : ℕ} (f : Cube (n+1) → ℝ) (k : ℕ) :
    2 * psTail f (k+1) ≤
      psTail (fun x => f (Fin.cons true x)) k +
      psTail (fun x => f (Fin.cons false x)) k := by
  unfold psTail
  rw [psHeadSum (n := n), ← Finset.sum_add_distrib, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro s _
  simpa [psSize, psCoeff] using
    psPairCut k (psSize n s) (psCoeff n (fun x => f (Fin.cons true x)) s)
      (psCoeff n (fun x => f (Fin.cons false x)) s)

theorem psSlice (m d k : ℕ) (f : Cube (m+d) → ℝ) :
    (2 : ℝ)^d * psTail f (k+d) ≤
      ∑ z : Cube d, psTail (fun y => f (psJoin m d z y)) k := by
  induction d with
  | zero => simp [psJoin]
  | succ d ih =>
    let F (b : Bool) (x : Cube (m+d)) := f (Fin.cons b x)
    have h : 2 * psTail f (k+d+1) ≤ psTail (F true) (k+d) + psTail (F false) (k+d) :=
      psPeel f (k+d)
    rw [psHeadSum (n := d)]
    calc
      _ = (2 : ℝ)^d * (2 * psTail f (k+d+1)) := by rw [pow_succ]; ring
      _ ≤ (2 : ℝ)^d * (psTail (F true) (k+d) + psTail (F false) (k+d)) :=
        mul_le_mul_of_nonneg_left h (by positivity)
      _ ≤ _ := by
        rw [mul_add]
        simpa [psJoin, F] using add_le_add (ih (F true)) (ih (F false))

private theorem psCoeffThree (n : ℕ) (q u v : Cube n → ℝ) (s : Cube n) :
    psCoeff n (fun x => q x + u x - v x) s =
      psCoeff n q s + psCoeff n u s - psCoeff n v s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h (b : Bool) := ih (fun x => q (Fin.cons b x))
      (fun x => u (Fin.cons b x)) (fun x => v (Fin.cons b x)) (fun i => s i.succ)
    cases hb : s 0 <;>
      simp only [psCoeff, hb, Bool.false_eq_true, if_false, if_true, h] <;> ring

private theorem psThreeSquares (a b c : ℝ) :
    (a+b-c)^2 ≤ 3 * (a^2+b^2+c^2) := by
  nlinarith only [sq_nonneg (a-b), sq_nonneg (a+c), sq_nonneg (b+c)]

theorem psTailThree {n : ℕ} (q u v : Cube n → ℝ) (k : ℕ) :
    psTail (fun x => q x + u x - v x) k ≤
      3 * (psTail q k + psTail u k + psTail v k) := by
  unfold psTail
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro s _
  by_cases hs : k ≤ psSize n s
  · simp only [hs, if_true, psCoeffThree]
    exact psThreeSquares _ _ _
  · simp [hs]

-- Q is the decoded sign and U,V are the two gated signs. The budget M
-- counts both gated supports together; it is not the mass of all slices.
theorem psGateBudget {m d r : ℕ} (f : Cube (m+d) → ℝ)
    (Q U V : Cube d → Cube m → ℝ) (w : Cube d → ℝ) (A H M : ℝ)
    (hH : 0 ≤ H)
    (he : ∀ z y, f (psJoin m d z y) = Q z y + U z y - V z y)
    (hQ : ∑ z, psTail (Q z) r ≤ A)
    (hgate : ∀ z, psTail (U z) r + psTail (V z) r ≤ H*w z)
    (hmass : ∑ z, w z ≤ M) :
    (2 : ℝ)^d * psTail f (r+d) ≤ 3*(A+H*M) := by
  apply (psSlice m d r f).trans
  calc
    _ ≤ ∑ z, 3 * (psTail (Q z) r + H*w z) := by
      apply Finset.sum_le_sum
      intro z _
      have e : (fun y => f (psJoin m d z y)) =
          (fun y => Q z y + U z y - V z y) := funext (he z)
      rw [e]
      apply (psTailThree (Q z) (U z) (V z) r).trans
      linarith only [hgate z]
    _ = 3 * ((∑ z, psTail (Q z) r) + H * ∑ z, w z) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add hQ (mul_le_mul_of_nonneg_left hmass hH)) (by norm_num)

-- Here r=k-d, W is the full tail, and K is the previous-dimension record.
-- The decoder costs 2√2 per unit ρ; the gates have degree ≤3d and
-- combined mean support ≤4ρδ.
theorem psRecordBound {r d W ρ δ K : ℝ}
    (hd : 1 ≤ d) (hdr : d ≤ r) (hW : 0 ≤ W) (hρ : 0 ≤ ρ)
    (h : Real.sqrt r * W ≤ 3*(ρ*(2*Real.sqrt 2) + (3*d*K)*(4*ρ*δ))) :
    Real.sqrt (r+d) * W ≤ (12 + 36*Real.sqrt 2*δ*K) * (d*ρ) := by
  have hroot : Real.sqrt (r+d) ≤ Real.sqrt 2 * Real.sqrt r := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    apply Real.sqrt_le_sqrt
    linarith
  have hmass : ρ ≤ d*ρ := by
    simpa using mul_le_mul_of_nonneg_right hd hρ
  calc
    _ ≤ Real.sqrt 2 * (Real.sqrt r * W) := by
      simpa [mul_assoc] using mul_le_mul_of_nonneg_right hroot hW
    _ ≤ Real.sqrt 2 * (3*(ρ*(2*Real.sqrt 2) + (3*d*K)*(4*ρ*δ))) :=
      mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)
    _ = 6*(Real.sqrt 2 * Real.sqrt 2)*ρ + (36*Real.sqrt 2*δ*K)*(d*ρ) := by ring
    _ ≤ _ := by
      rw [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      linarith only [hmass]

theorem psRecordCutoff {δ : ℝ} (hδ : δ ≤ 1/128) :
    36*Real.sqrt 2*δ < 1/2 := by
  have hs : Real.sqrt 2 < 3/2 := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hh := mul_le_mul_of_nonneg_left hδ (show 0 ≤ 36*Real.sqrt 2 by positivity)
  linarith only [hh, hs]
```
