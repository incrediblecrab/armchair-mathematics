```lean
noncomputable def mgGate {n : ℕ} (S : Finset (Fin n)) (z : Cube n) :
    MvPolynomial (Fin n) ℝ :=
  ∏ j ∈ S, (MvPolynomial.X j + MvPolynomial.C (cubeCoord z j))

theorem mgGateDegree {n : ℕ} (S : Finset (Fin n)) (z : Cube n) :
    (mgGate S z).totalDegree ≤ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [mgGate]
  | @insert i S hi ih =>
    let L : MvPolynomial (Fin n) ℝ := MvPolynomial.X i + MvPolynomial.C (cubeCoord z i)
    have hL : L.totalDegree ≤ 1 :=
      (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) (by simp))
    have hg : mgGate (insert i S) z = L * mgGate S z := by simp [mgGate, L, hi]
    rw [hg]
    have hm := MvPolynomial.totalDegree_mul L (mgGate S z)
    simp only [Finset.card_insert_of_notMem hi]
    omega

theorem mgGateNZ {n : ℕ} (S : Finset (Fin n)) (x z : Cube n) :
    polynomialValue (mgGate S z) x ≠ 0 ↔ ∀ j ∈ S, x j = z j := by
  classical
  have signTest (j : Fin n) : cubeCoord x j + cubeCoord z j ≠ 0 ↔ x j = z j := by
    cases hx : x j <;> cases hz : z j <;> norm_num [cubeCoord, hx, hz]
  simp only [polynomialValue, mgGate, map_prod, map_add, MvPolynomial.eval_X,
    MvPolynomial.eval_C, Finset.prod_ne_zero_iff, signTest]

theorem mgPinTwo (r a b : ℝ) (hr : r ≠ 0) (hs : 1-r ≠ 0)
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
    (hp : r*a + (1-r)*b = 1 ∨ r*a + (1-r)*b = -1) :
    a = r*a + (1-r)*b ∧ b = r*a + (1-r)*b := by
  have hab : a = b := by
    by_contra hn
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hp with h | h <;>
      first | exact hn rfl | exact hr (by linarith) | exact hs (by linarith)
  subst b
  constructor <;> ring

-- Only a certificate for this single pinned bit is needed, not a simultaneous
-- certificate for every first moment. B consists of hits on fibers of size > 2.
theorem mgPinnedTransfer {n d t : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (hp : p.totalDegree ≤ d) (B : Finset (Cube n))
    (thin : ∀ q : MvPolynomial (Fin n) ℝ, q.totalDegree ≤ d+t+1 →
      (∀ x, polynomialValue q x ≠ 0 → x ∈ B) → ∀ z, polynomialValue q z = 0)
    (i : Fin n) (A : Cube n → ℝ)
    (hgood : ∀ x, polynomialValue p x ≠ 0 → x ∉ B → (A x = 1 ∨ A x = -1) →
      cubeCoord x i = A x)
    (z : Cube n) (hz : polynomialValue p z ≠ 0) (hpin : A z = 1 ∨ A z = -1)
    (S : Finset (Fin n)) (hs : S.card ≤ t)
    (hcert : ∀ x, (∀ j ∈ S, x j = z j) → A x = A z) :
    cubeCoord z i = A z := by
  classical
  let L : MvPolynomial (Fin n) ℝ := MvPolynomial.X i - MvPolynomial.C (A z)
  let q := p * mgGate S z * L
  have hL : L.totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) (by simp))
  have hq : q.totalDegree ≤ d+t+1 := by
    change (p * mgGate S z * L).totalDegree ≤ _
    have := mgGateDegree S z
    have := MvPolynomial.totalDegree_mul p (mgGate S z)
    have := MvPolynomial.totalDegree_mul (p * mgGate S z) L
    omega
  have he (x : Cube n) : polynomialValue q x =
      polynomialValue p x * polynomialValue (mgGate S z) x * (cubeCoord x i - A z) := by
    simp [q, L, polynomialValue]
  have sub (x : Cube n) (hx : polynomialValue q x ≠ 0) : x ∈ B := by
    rw [he] at hx
    obtain ⟨hl,hd⟩ := mul_ne_zero_iff.mp hx
    obtain ⟨hpx,hgx⟩ := mul_ne_zero_iff.mp hl
    have ha := hcert x ((mgGateNZ S x z).1 hgx)
    by_contra hb
    exact hd (sub_eq_zero.mpr ((hgood x hpx hb (ha.symm ▸ hpin)).trans ha))
  have hzero := thin q hq sub z
  rw [he] at hzero
  have hg := (mgGateNZ S z z).2 (fun _ _ => rfl)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left (mul_ne_zero hz hg))
```
