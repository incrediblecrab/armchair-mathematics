```lean
section
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def pentBit (x : Cube (Fin 5)) : Bool :=
  (x 0 && x 1 && !(x 2)) || (x 1 && x 2 && !(x 3)) ||
  (x 2 && x 3 && !(x 4)) || (x 3 && x 4 && !(x 0)) ||
  (x 4 && x 0 && !(x 1))

private def pentInt (b : Bool) : ℤ := if b then -1 else 1

private def pentWalsh (s : Finset (Fin 5)) : ℤ :=
  ∑ x : Cube (Fin 5), pentInt (pentBit x) * ∏ i ∈ s, pentInt (x i)

private theorem pentWalsh_cert :
    (∀ s : Finset (Fin 5), 3 < s.card → pentWalsh s = 0) ∧
    (∃ s : Finset (Fin 5), s.card = 3 ∧ pentWalsh s ≠ 0) := by
  decide

private theorem pentCoeff (s : Finset (Fin 5)) :
    fourierCoeff (fun x => sign (pentBit x)) s =
      (32 : ℝ)⁻¹ * (pentWalsh s : ℝ) := by
  classical
  have h (b : Bool) : (pentInt b : ℝ) = sign b := by
    cases b <;> norm_num [pentInt, sign]
  simp [fourierCoeff, average, character, pentWalsh, Cube, h] <;>
    first
    | rfl
    | exact Finset.sum_congr (by ext x; simp) (fun _ _ => rfl)
    | congr!

theorem pentagon_isBoolean : IsBoolean (fun x => sign (pentBit x)) := by
  intro x
  cases h : pentBit x <;> simp [h, sign]

theorem pentagon_degree :
    fourierDegree (fun x => sign (pentBit x)) = 3 := by
  classical
  obtain ⟨hz, s, hs, hn⟩ := pentWalsh_cert
  apply le_antisymm
  · unfold fourierDegree
    refine Finset.sup_le ?_
    intro t ht
    by_contra! h
    exact (Finset.mem_filter.mp ht).2 (by simp [pentCoeff, hz t h])
  · rw [← hs]
    unfold fourierDegree
    apply Finset.le_sup (f := Finset.card)
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [pentCoeff]
    exact mul_ne_zero (by norm_num) (by exact_mod_cast hn)

private abbrev PentTuple := Bool × Bool × Bool × Bool × Bool

private def pentEquiv : PentTuple ≃ Cube (Fin 5) where
  toFun b := ![b.1, b.2.1, b.2.2.1, b.2.2.2.1, b.2.2.2.2]
  invFun x := (x 0, x 1, x 2, x 3, x 4)
  left_inv := by rintro ⟨a,b,c,d,e⟩; rfl
  right_inv := by intro x; funext i; fin_cases i <;> rfl

noncomputable def pentPoly (v : Fin 5 → ℝ) : ℝ :=
  v 0 * v 1 * (1-v 2) + v 1 * v 2 * (1-v 3) +
  v 2 * v 3 * (1-v 4) + v 3 * v 4 * (1-v 0) +
  v 4 * v 0 * (1-v 1)

theorem pentagon_response (v : Fin 5 → ℝ) :
    (∑ x : Cube (Fin 5), (if pentBit x then (1:ℝ) else 0) *
      ∏ i, (if x i then v i else 1-v i)) = pentPoly v := by
  let f (x : Cube (Fin 5)) : ℝ :=
    (if pentBit x then 1 else 0) * ∏ i, (if x i then v i else 1-v i)
  change ∑ x, f x = pentPoly v
  rw [← Equiv.sum_comp pentEquiv f]
  simp [PentTuple, Fintype.sum_prod_type, f, pentEquiv, pentBit, pentPoly,
    Fin.prod_univ_succ] <;> ring

noncomputable def pentMass (p : ℝ) : ℝ :=
  ∑ i : Fin 5, |pentPoly (Function.update (fun _ => p) i 1) -
                 pentPoly (Function.update (fun _ => p) i 0)|

theorem pentagon_mass (p : ℝ) : pentMass p = 5 * |2*p - 3*p^2| := by
  have h (i : Fin 5) :
      pentPoly (Function.update (fun _ => p) i 1) -
      pentPoly (Function.update (fun _ => p) i 0) = 2*p-3*p^2 := by
    fin_cases i <;> norm_num [pentPoly, Function.update] <;> ring
  simp [pentMass, h, nsmul_eq_mul]

theorem pentagon_golden_stationary :
    let p : ℝ := (5 - Real.sqrt 5)/10
    0 < p ∧ p < 1/2 ∧ pentPoly (fun _ => p) = p ∧
      pentMass p = (1 + Real.sqrt 5)/2 := by
  dsimp only
  set p : ℝ := (5 - Real.sqrt 5)/10 with hdef
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  have hn := Real.sqrt_nonneg (5:ℝ)
  have hp : 0 < p := by rw [hdef]; nlinarith
  have hh : p < 1/2 := by rw [hdef]; nlinarith
  have he : 5*p*(1-p) = 1 := by rw [hdef]; nlinarith
  have ha : 0 ≤ 2*p-3*p^2 := by
    nlinarith [mul_nonneg hp.le (show 0 ≤ 2-3*p by linarith)]
  refine ⟨hp, hh, ?_, ?_⟩
  · calc
      pentPoly (fun _ => p) = p * (5*p*(1-p)) := by unfold pentPoly; ring
      _ = p := by rw [he, mul_one]
  · rw [pentagon_mass, abs_of_nonneg ha]
    nlinarith [he, hdef]

theorem pentagon_golden_subcritical :
    ((1 + Real.sqrt 5)/2 : ℝ)^2 < 3 := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  have h : Real.sqrt 5 < 3 := by nlinarith [Real.sqrt_nonneg (5:ℝ)]
  nlinarith

theorem selector_dyadic_tracking_step (r : ℕ) {u v p : ℝ}
    (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) (hl : u ≤ p) (hr : p ≤ v) :
    ∃ k : ℕ, k ≤ 2^r ∧
      let w := (k : ℝ)/(2:ℝ)^r
      let a := (p-u)/(v-u)
      0 ≤ a-w ∧ a-w < 1/(2:ℝ)^r ∧
      0 ≤ p-((1-w)*u+w*v) ∧ p-((1-w)*u+w*v) < 1/(2:ℝ)^r := by
  let N := (2:ℝ)^r
  let a := (p-u)/(v-u)
  have hN : 0 < N := by dsimp [N]; positivity
  have hd : 0 < v-u := sub_pos.mpr huv
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hl) hd.le
  have hle : a ≤ 1 := (div_le_iff₀ hd).mpr (by linarith)
  let k := ⌊a*N⌋₊
  have hlo : (k : ℝ) ≤ a*N := Nat.floor_le (mul_nonneg ha hN.le)
  have hhi : a*N < (k : ℝ)+1 := Nat.lt_floor_add_one _
  have hk : (k : ℝ) ≤ (2:ℝ)^r :=
    hlo.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hle hN.le)
  refine ⟨k, by exact_mod_cast hk, ?_⟩
  let w := (k:ℝ)/N
  change 0 ≤ a-w ∧ a-w < 1/N ∧
    0 ≤ p-((1-w)*u+w*v) ∧ p-((1-w)*u+w*v) < 1/N
  have hw : w*N = (k:ℝ) := div_mul_cancel₀ _ hN.ne'
  have h0 : 0 ≤ a-w := sub_nonneg.mpr ((div_le_iff₀ hN).mpr hlo)
  have h1 : a-w < 1/N := by
    apply (lt_div_iff₀ hN).mpr
    rw [sub_mul, hw]
    linarith
  have hea : a*(v-u) = p-u := div_mul_cancel₀ _ hd.ne'
  have he : p-((1-w)*u+w*v) = (a-w)*(v-u) := by
    rw [sub_mul, hea]
    ring
  rw [he]
  refine ⟨h0, h1, mul_nonneg h0 hd.le, ?_⟩
  exact (mul_le_of_le_one_right h0 (by linarith : v-u ≤ 1)).trans_lt h1

end
```
