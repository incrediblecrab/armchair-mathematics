```lean
def transferPlane (a c : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![a - c, c * (2 * a - c); 1, -(a - c)]

theorem transferPlane_sq (a c : ℂ) :
    transferPlane a c ^ 2 = algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) (a ^ 2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [transferPlane, pow_two, Matrix.mul_apply, Fin.sum_univ_two,
      Algebra.algebraMap_eq_smul_one] <;> ring

theorem transferPlane_polynomial_corners (p : Polynomial ℂ) :
    ∃ v : Polynomial ℂ, ∀ a c : ℂ,
      (Polynomial.aeval (transferPlane a c) p) 0 0 = p.eval a - c * v.eval a ∧
      (Polynomial.aeval (transferPlane a c) p) 1 0 = v.eval a := by
  let M := Matrix (Fin 2) (Fin 2) ℂ
  let good (p : Polynomial ℂ) : Prop :=
    ∃ u v : Polynomial ℂ, p = u + Polynomial.X * v ∧ ∀ a c : ℂ,
      Polynomial.aeval (transferPlane a c) p =
        algebraMap ℂ M (u.eval a) + algebraMap ℂ M (v.eval a) * transferPlane a c
  have constGood (s : ℂ) : good (Polynomial.C s) := by
    refine ⟨Polynomial.C s, 0, by simp, fun a c => ?_⟩
    simp [M]
  have addGood (p q : Polynomial ℂ) (hp : good p) (hq : good q) : good (p + q) := by
    obtain ⟨u, v, huv, hp'⟩ := hp
    obtain ⟨r, s, hrs, hq'⟩ := hq
    refine ⟨u + r, v + s, by rw [huv, hrs]; ring, fun a c => ?_⟩
    rw [map_add, hp', hq', Polynomial.eval_add, Polynomial.eval_add,
      map_add, map_add, add_mul]
    abel
  have step (p : Polynomial ℂ) (hp : good p) : good (p * Polynomial.X) := by
    obtain ⟨u, v, huv, hp'⟩ := hp
    refine ⟨v * Polynomial.X ^ 2, u, by rw [huv]; ring, fun a c => ?_⟩
    rw [map_mul, Polynomial.aeval_X, hp', add_mul, mul_assoc, ← pow_two,
      transferPlane_sq, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, map_mul]
    exact add_comm _ _
  have allGood (q : Polynomial ℂ) : good q := by
    induction q using Polynomial.induction_on' with
    | add f g hf hg => exact addGood f g hf hg
    | monomial n s =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      induction n with
      | zero => simpa using constGood s
      | succ n ih => simpa only [pow_succ, ← mul_assoc] using step _ ih
  obtain ⟨u, v, huv, hp⟩ := allGood p
  refine ⟨v, fun a c => ?_⟩
  have he : p.eval a = u.eval a + a * v.eval a := by
    rw [huv, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]
  rw [hp, he]
  change
    (algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) (u.eval a) +
      algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) (v.eval a) * transferPlane a c) 0 0 = _ ∧
    (algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) (u.eval a) +
      algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) (v.eval a) * transferPlane a c) 1 0 = _
  simp [Algebra.algebraMap_eq_smul_one, transferPlane] <;> ring

def flatFilter (s : ℝ) (n : ℕ) : ℝ :=
  ∏ i ∈ Finset.range n, (1 - (1 - s) ^ (i + 1))

theorem flatFilter_scale_cap (k n : ℕ) (hn : k + 1 ≤ n) :
    let a := ((k : ℝ) + 1)⁻¹
    0 ≤ flatFilter (a ^ 2) n ∧ flatFilter (a ^ 2) n ≤ a ^ (k + 1) := by
  let a := ((k : ℝ) + 1)⁻¹
  have hk : 0 < (k : ℝ) + 1 := by positivity
  have ha : 0 < a := inv_pos.mpr hk
  have ha1 : a ≤ 1 := by
    dsimp [a]
    rw [inv_eq_one_div, div_le_iff₀ hk, one_mul]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hr : 0 ≤ 1 - a ^ 2 := by nlinarith [mul_nonneg ha.le (sub_nonneg.mpr ha1)]
  have hr1 : 1 - a ^ 2 ≤ 1 := by nlinarith [sq_nonneg a]
  have hpos (i : ℕ) : 0 ≤ 1 - (1 - a ^ 2) ^ i :=
    sub_nonneg.mpr (pow_le_one₀ hr hr1)
  have bern (i : ℕ) : 1 - (1 - a ^ 2) ^ i ≤ (i : ℝ) * a ^ 2 := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ, Nat.cast_succ]
      nlinarith [mul_nonneg (hpos i) (sq_nonneg a)]
  have prefix : flatFilter (a ^ 2) (k + 1) ≤ a ^ (k + 1) := by
    calc
      _ ≤ ∏ _i ∈ Finset.range (k + 1), a := by
        apply Finset.prod_le_prod
        · intro i _; exact hpos _
        · intro i hi
          have hi' : (i + 1 : ℝ) ≤ (k : ℝ) + 1 := by
            exact_mod_cast Finset.mem_range.mp hi |> Nat.succ_le_of_lt
          calc
            _ ≤ ((i + 1 : ℕ) : ℝ) * a ^ 2 := bern _
            _ ≤ ((k : ℝ) + 1) * a ^ 2 := by
              push_cast
              exact mul_le_mul_of_nonneg_right hi' (sq_nonneg a)
            _ = a := by dsimp [a]; field_simp
      _ = _ := by simp
  have dec (i : ℕ) : flatFilter (a ^ 2) (i + 1) ≤ flatFilter (a ^ 2) i := by
    unfold flatFilter
    rw [Finset.prod_range_succ]
    exact mul_le_of_le_one_right (Finset.prod_nonneg fun j _ => hpos _)
      (sub_le_self _ (pow_nonneg hr _))
  exact ⟨Finset.prod_nonneg (fun i _ => hpos _), ((antitone_nat_of_succ_le dec) hn).trans prefix⟩
```
