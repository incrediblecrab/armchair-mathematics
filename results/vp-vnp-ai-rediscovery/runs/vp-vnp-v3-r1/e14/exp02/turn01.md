```lean
namespace CutWire

def ix (b : ℕ) (hb : 0 < b) (n : ℕ) : Fin (2 * b) :=
  if h : n < b then ⟨n, by omega⟩
  else ⟨b + (n - b) % b, by have := Nat.mod_lt (n - b) hb; omega⟩

theorem pow_ix {R : Type*} [Monoid R] (z : R) (b : ℕ) (hb : 0 < b)
    (hz : z ^ (2 * b) = z ^ b) (n : ℕ) :
    z ^ n = z ^ (ix b hb n).val := by
  by_cases hn : n < b
  · simp [ix, hn]
  · have hh : z ^ b * z ^ b = z ^ b := by
      simpa only [two_mul, pow_add] using hz
    have absorb (k : ℕ) : z ^ b * (z ^ b) ^ k = z ^ b := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, ← mul_assoc, ih, hh]
    have he : n = b + b * ((n - b) / b) + (n - b) % b := by
      have := Nat.mod_add_div (n - b) b
      omega
    calc
      z ^ n = z ^ (b + b * ((n - b) / b) + (n - b) % b) :=
        congrArg (fun k : ℕ => z ^ k) he
      _ = z ^ (ix b hb n).val := by
        rw [pow_add, pow_add, pow_mul, absorb]
        simp only [ix, dif_neg hn, pow_add]

section Scaled

variable {R : Type*} [CommRing R] [CharP R 2]

private theorem frob_add (x y : R) (k : ℕ) :
    (x + y) ^ (2 ^ k) = x ^ (2 ^ k) + y ^ (2 ^ k) := by
  have h2 : (2 : R) = 0 := by
    simpa only [one_add_one_eq_two] using CharTwo.add_self_eq_zero (1 : R)
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [pow_succ 2 k, pow_mul, ih, add_sq, h2, zero_mul, mul_zero,
      zero_add, add_zero]

variable [Algebra (ZMod 2) R] {V : Type*} {r : ℕ}

noncomputable def bitEval (t : R) (x : V → R) (e : Fin r → Bool) :
    MvPolynomial (V ⊕ Fin r) (ZMod 2) →ₐ[ZMod 2] R :=
  aeval (Sum.elim (fun i => t * x i) fun i => if e i then 1 else 0)

theorem bitEval_pow_bit (t : R) (x : V → R) (e : Fin r → Bool)
    (k : ℕ) (ht : t ^ (2 ^ k) = 0) (p : MvPolynomial (V ⊕ Fin r) (ZMod 2)) :
    (bitEval t x e p) ^ (2 ^ k) = 0 ∨ (bitEval t x e p) ^ (2 ^ k) = 1 := by
  have hn : (2 : ℕ) ^ k ≠ 0 := by positivity
  have h2 : (2 : R) = 0 := by
    simpa only [one_add_one_eq_two] using CharTwo.add_self_eq_zero (1 : R)
  induction p using MvPolynomial.induction_on with
  | C c =>
    have hc : c = 0 ∨ c = 1 := by fin_cases c <;> decide
    rcases hc with rfl | rfl <;> simp [hn]
  | add p q hp hq =>
    simp only [map_add, frob_add]
    rcases hp with hp | hp <;> rcases hq with hq | hq <;>
      simp [hp, hq, CharTwo.add_self_eq_zero, h2]
  | mul_X p v hp =>
    have hv : (bitEval t x e (X v)) ^ (2 ^ k) = 0 ∨
        (bitEval t x e (X v)) ^ (2 ^ k) = 1 := by
      cases v with
      | inl i => exact Or.inl (by simp [bitEval, mul_pow, ht])
      | inr i => cases hi : e i <;> simp [bitEval, hi, hn]
    simp only [map_mul, mul_pow]
    rcases hp with hp | hp <;> rcases hv with hv | hv <;> simp [hp, hv]

theorem bitEval_cap (t : R) (x : V → R) (e : Fin r → Bool)
    (k : ℕ) (ht : t ^ (2 ^ k) = 0) (p : MvPolynomial (V ⊕ Fin r) (ZMod 2)) :
    (bitEval t x e p) ^ (2 * (2 ^ k)) = (bitEval t x e p) ^ (2 ^ k) := by
  rw [two_mul, pow_add]
  rcases bitEval_pow_bit t x e k ht p with h | h <;> simp [h]

end Scaled

-- In a product decomposition of the joint moments of the live wires,
-- duplicating one wire introduces just one new Fin (2*b) summation index.
-- The weights may include arbitrary moments of the untouched wires.
theorem copy_rank_step {R Ω A : Type*} [CommSemiring R] [Fintype Ω] [Fintype A]
    (b : ℕ) (hb : 0 < b) (z w : Ω → R)
    (hz : ∀ o, z o ^ (2 * b) = z o ^ b)
    (weight : A → R) (u : A → Fin (2 * b) → R)
    (hu : ∀ h : Fin (2 * b),
      (∑ o, w o * z o ^ h.val) = ∑ a, weight a * u a h)
    (i j : Fin (2 * b)) :
    (∑ o, w o * (z o ^ i.val * z o ^ j.val)) =
      ∑ a, ∑ h : Fin (2 * b), weight a *
        ((if h = i then (1 : R) else 0) * u a (ix b hb (h.val + j.val))) := by
  classical
  calc
    _ = ∑ o, w o * z o ^ (ix b hb (i.val + j.val)).val := by
      apply Finset.sum_congr rfl
      intro o _
      exact congrArg (fun s => w o * s)
        ((pow_add (z o) i.val j.val).symm.trans
          (pow_ix (z o) b hb (hz o) (i.val + j.val)))
    _ = ∑ a, weight a * u a (ix b hb (i.val + j.val)) := hu _
    _ = _ := by simp [ite_mul, mul_ite]

end CutWire
```
