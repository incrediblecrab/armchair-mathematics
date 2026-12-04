```lean
noncomputable section
open Classical

-- The weighted number of top monomials of the six-input cubic after composition.
def ctGateW (w : Fin 6 → ℝ) : ℝ :=
  w 0*w 1*w 2 + w 0*w 1*w 3 + w 0*w 2*w 4 + w 0*w 4*w 5 +
  w 0*w 3*w 5 + w 1*w 2*w 5 + w 1*w 4*w 5 + w 1*w 3*w 4 +
  w 2*w 3*w 4 + w 2*w 3*w 5

private theorem ctGate_shift (u : Fin 6 → ℝ) (hu : ∀ j, 0 ≤ u j) (i : Fin 6) :
    0 ≤ (1 + (u i + 1)) * ctGateW (Function.update (fun j => u j + 1) i 0) -
      ctGateW (fun j => u j + 1) := by
  have h0 := hu 0
  have h1 := hu 1
  have h2 := hu 2
  have h3 := hu 3
  have h4 := hu 4
  have h5 := hu 5
  fin_cases i <;> norm_num [ctGateW, Function.update] <;> ring_nf <;> positivity

theorem ctGate_odds (w : Fin 6 → ℝ) (i : Fin 6) (hw : ∀ j, 1 ≤ w j) :
    ctGateW w ≤ (1 + w i) * ctGateW (Function.update w i 0) := by
  simpa only [sub_add_cancel] using sub_nonneg.mp
    (ctGate_shift (fun j => w j - 1) (fun j => sub_nonneg.mpr (hw j)) i)

theorem ctGate_affine (w : Fin 6 → ℝ) (i : Fin 6) (z : ℝ) :
    ctGateW (Function.update w i (z*w i)) =
      z * ctGateW w + (1-z) * ctGateW (Function.update w i 0) := by
  fin_cases i <;> norm_num [ctGateW, Function.update] <;> ring

-- Upgrading a minimum-weight child contracts the relative increment by 1/2.
theorem ctGate_step (w : Fin 6 → ℝ) (i : Fin 6) (hw : ∀ j, 1 ≤ w j)
    (hi : w i = 1) (q : ℝ) (hq : 1 ≤ q) :
    2 * ctGateW (Function.update w i (q*w i)) ≤ (q+1)*ctGateW w := by
  rw [ctGate_affine]
  have h := ctGate_odds w i hw
  rw [hi] at h
  nlinarith only [mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr h)]

-- The fraction through any child of weight ≤ q is at most q/(1+q).
theorem ctGate_share (w : Fin 6 → ℝ) (i : Fin 6) (hw : ∀ j, 1 ≤ w j)
    (q : ℝ) (hq : w i ≤ q) :
    (1+q)*(ctGateW w - ctGateW (Function.update w i 0)) ≤ q*ctGateW w := by
  have hn (j : Fin 6) : 0 ≤ Function.update w i 0 j := by
    by_cases hj : j = i
    · subst j
      simp
    · rw [Function.update_of_ne hj]
      linarith [hw j]
  have h0 := hn 0
  have h1 := hn 1
  have h2 := hn 2
  have h3 := hn 3
  have h4 := hn 4
  have h5 := hn 5
  have ha : 0 ≤ ctGateW (Function.update w i 0) := by
    unfold ctGateW
    positivity
  nlinarith only [ctGate_odds w i hw, mul_nonneg (sub_nonneg.mpr hq) ha]

-- Apply to x_j = log(M_j/M_0). The first query costs one and can reduce
-- log-count by at most loss. Consecutive examples are at most step apart.
theorem ct_charge_chain (N : ℕ) (x v : ℕ → ℝ) (step loss : ℝ)
    (hs : 0 ≤ step) (hl : 0 < loss) (hx : x 0 = 0)
    (hstep : ∀ i < N, x (i+1) ≤ x i + step)
    (hbase : ∀ j ≤ N, 1 ≤ v j)
    (hinc : ∀ i j, i < j → j ≤ N → x i + loss ≤ x j → 1 + v i ≤ v j) :
    ∀ j ≤ N, x j ≤ (step+loss) * v j := by
  classical
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    have hpos : 0 ≤ step+loss := by linarith
    by_cases small : x j ≤ step + loss
    · have hp := mul_le_mul_of_nonneg_left (hbase j hj) hpos
      linarith only [small, hp]
    · have hex : ∃ t : ℕ, x j - loss < x t := ⟨j, by linarith⟩
      let k := Nat.find hex
      have hk : x j - loss < x k := Nat.find_spec hex
      have hkj : k ≤ j := Nat.find_min' hex (show x j - loss < x j by linarith)
      have hkn : k ≠ 0 := by
        intro hz
        rw [hz, hx] at hk
        linarith
      let i := k-1
      have hik : i < k := by dsimp [i]; omega
      have hi1 : i+1 = k := by dsimp [i]; omega
      have hlo : ¬ x j - loss < x i := Nat.find_min hex hik
      have hiN : i < N := by omega
      have hij : i < j := by omega
      have hadj := hstep i hiN
      rw [hi1] at hadj
      have hprev := ih i hij (Nat.le_of_lt hiN)
      have hgain := hinc i j hij hj (by linarith)
      have hscaled := mul_le_mul_of_nonneg_left hgain hpos
      linarith only [hk, hadj, hprev, hscaled]

theorem ct_chain_log_scale (s : ℝ) (hs : 2 ≤ s) :
    (Real.log (1 + 9/s) + Real.log (1 + 10/(s-1))) * s ≤ 29 := by
  have h : 0 < s := by linarith
  have h' : 0 < s-1 := by linarith
  have ha := Real.log_le_sub_one_of_pos (show 0 < 1 + 9/s by positivity)
  have hb := Real.log_le_sub_one_of_pos (show 0 < 1 + 10/(s-1) by positivity)
  have hc : (10 : ℝ)/(s-1) ≤ 20/s := (div_le_div_iff₀ h' h).2 (by linarith)
  apply (le_div_iff₀ h).mp
  linarith only [ha, hb, hc]

end
```
