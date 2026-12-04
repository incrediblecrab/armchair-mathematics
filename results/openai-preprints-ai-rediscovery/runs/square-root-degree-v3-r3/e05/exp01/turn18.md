```lean
section
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private def pentBit (x : Cube (Fin 5)) : Bool :=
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
  simp [fourierCoeff, average, character, pentWalsh, Cube, Fintype.card_fun, h]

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

private noncomputable def pentPoly (v : Fin 5 → ℝ) : ℝ :=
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
  simp [PentTuple, Fintype.sum_prod_type, Fintype.sum_bool, f, pentEquiv,
    pentBit, pentPoly, Fin.prod_univ_succ] <;> ring

private noncomputable def pentMass (p : ℝ) : ℝ :=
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

end
```
