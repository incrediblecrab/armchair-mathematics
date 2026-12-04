```lean
open MvPolynomial
open scoped Polynomial

theorem mixed_repeated_lift_certificate {K : Type*} [Field K] :
    let A := MvPolynomial (Fin 2) K
    let R := MvPolynomial (Fin 3) K
    let s : A := X 0
    let t : A := X 1
    let x : R := X 0
    let y : R := X 1
    let z : R := X 2
    let D := 1 + z*y^2
    let h := t-s^2
    let ρ : R →ₐ[K] A := aeval ![s, h, 0]
    let b : A →ₐ[K] R := aeval ![x, x^2+y*D^2]
    let b' : A →ₐ[K] R := aeval ![x, x^2+y]
    (∀ a, ρ (b a) = a ∧ ρ (b' a) = a) ∧ ρ D = 1 ∧
      b h = D^2 * b' h ∧ b' h = y ∧ ¬ D^3 ∣ b h := by
  dsimp only
  let A := MvPolynomial (Fin 2) K
  let R := MvPolynomial (Fin 3) K
  let s : A := X 0
  let t : A := X 1
  let x : R := X 0
  let y : R := X 1
  let z : R := X 2
  let D := 1 + z*y^2
  let h := t-s^2
  let ρ : R →ₐ[K] A := aeval ![s, h, 0]
  let b : A →ₐ[K] R := aeval ![x, x^2+y*D^2]
  let b' : A →ₐ[K] R := aeval ![x, x^2+y]
  have rx : ρ x = s := aeval_X _ _
  have ry : ρ y = h := aeval_X _ _
  have rz : ρ z = 0 := aeval_X _ _
  have rd : ρ D = 1 := by simp [D, rz]
  have bs : b s = x := aeval_X _ _
  have bt : b t = x^2+y*D^2 := aeval_X _ _
  have cs : b' s = x := aeval_X _ _
  have ct : b' t = x^2+y := aeval_X _ _
  have left (f : A →ₐ[K] R) (u : R) (hs : f s = x)
      (ht : f t = x^2 + u) (hu : ρ u = h) : ρ.comp f = AlgHom.id K A := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · change ρ (f s) = s
      rw [hs, rx]
    · change ρ (f t) = t
      rw [ht, map_add, map_pow, rx, hu]
      dsimp only [h]
      ring
  have l := left b _ bs bt (by rw [map_mul, map_pow, rd, ry, one_pow, mul_one])
  have l' := left b' _ cs ct ry
  have bh : b h = D^2*y := by
    change b (t-s^2) = _
    rw [map_sub, map_pow, bs, bt]
    ring
  have ch : b' h = y := by
    change b' (t-s^2) = _
    rw [map_sub, map_pow, cs, ct]
    ring
  change (∀ a, ρ (b a) = a ∧ ρ (b' a) = a) ∧ ρ D = 1 ∧
    b h = D^2 * b' h ∧ b' h = y ∧ ¬ D^3 ∣ b h
  refine ⟨fun a => ⟨DFunLike.congr_fun l a, DFunLike.congr_fun l' a⟩,
    rd, ch.symm ▸ bh, ch, ?_⟩
  rintro ⟨v, hv⟩
  have dn : D ≠ 0 := fun he => one_ne_zero (α := A) (rd.symm.trans (he ▸ map_zero ρ))
  have hy : y = D*v := by
    apply mul_left_cancel₀ (pow_ne_zero 2 dn)
    calc
      D^2*y = b h := bh.symm
      _ = D^3*v := hv
      _ = D^2*(D*v) := by ring
  let f := MvPolynomial.eval (![0, 1, -1] : Fin 3 → K)
  have fy : f y = 1 := MvPolynomial.eval_X _
  have fz : f z = -1 := MvPolynomial.eval_X _
  have fd : f D = 0 := by simp [D, fy, fz]
  exact one_ne_zero (α := K) (by simpa only [map_mul, fy, fd, zero_mul] using congrArg f hy)

-- A test for a limitation of the repair: b(s)=x, b(t)=y+zy²+z².
-- After ANY base specialization t=a, the polynomial, monic quadratic
-- in z, has no polynomial root in the other variable y.
theorem mixed_all_specializations_no_root {B : Type*} [CommRing B] [IsDomain B]
    (a : B) (v : B[X]) :
    v^2 + Polynomial.X^2*v + (Polynomial.X - Polynomial.C a) ≠ 0 := by
  intro he
  have h : v * (v + Polynomial.X^2) = -(Polynomial.X - Polynomial.C a) := by
    linear_combination he
  have nh : -(Polynomial.X - Polynomial.C a) ≠ 0 :=
    neg_ne_zero.mpr (Polynomial.X_sub_C_ne_zero a)
  have hn : v * (v + Polynomial.X^2) ≠ 0 := h ▸ nh
  have n₁ : v ≠ 0 := fun e => hn (by rw [e, zero_mul])
  have n₂ : v + Polynomial.X^2 ≠ 0 := fun e => hn (by rw [e, mul_zero])
  have d := congrArg Polynomial.natDegree h
  rw [Polynomial.natDegree_mul n₁ n₂, Polynomial.natDegree_neg,
    Polynomial.natDegree_X_sub_C] at d
  have le := Polynomial.natDegree_sub_le (v + Polynomial.X^2) v
  have e : v + Polynomial.X^2 - v = Polynomial.X^2 := by ring
  rw [e, Polynomial.natDegree_pow, Polynomial.natDegree_X] at le
  omega

-- Over the generic base the old chart parameter z does not generate
-- the curve's function field: no fraction N(z)/Q(z) can equal y.
theorem mixed_unit_free_chart_not_birational {K : Type*} [Field K]
    (a : K) (N Q : K[X]) (hq : Q ≠ 0) :
    Polynomial.X*N^2 + N*Q + (Polynomial.X^2-Polynomial.C a)*Q^2 ≠ 0 := by
  let Z := (Polynomial.X : K[X])
  let H := Z^2-Polynomial.C a
  change Z*N^2 + N*Q + H*Q^2 ≠ 0
  have hZ : Z.natDegree = 1 := Polynomial.natDegree_X
  have hz : Z ≠ 0 := Polynomial.X_ne_zero
  have dh : H.natDegree = 2 := by
    have hu := Polynomial.natDegree_sub_le (Z^2) (Polynomial.C a)
    have hl := Polynomial.natDegree_add_le H (Polynomial.C a)
    have e : H + Polynomial.C a = Z^2 := sub_add_cancel _ _
    rw [e, Polynomial.natDegree_pow, hZ, Polynomial.natDegree_C, Nat.max_zero] at hl
    change H.natDegree ≤ max _ _ at hu
    rw [Polynomial.natDegree_pow, hZ, Polynomial.natDegree_C, Nat.max_zero] at hu
    omega
  have nh : H ≠ 0 := by intro e; simp [e] at dh
  by_cases hn : N = 0
  · simpa only [hn, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul, zero_add]
      using (show 0 + 0 + H*Q^2 ≠ 0 by simpa using mul_ne_zero nh (pow_ne_zero 2 hq))
  intro he
  have e₁ : Z*N^2 = -(N*Q + H*Q^2) := by linear_combination he
  have e₂ : H*Q^2 = -(Z*N^2 + N*Q) := by linear_combination he
  have d₁ := Polynomial.natDegree_add_le (N*Q) (H*Q^2)
  have d₂ := Polynomial.natDegree_add_le (Z*N^2) (N*Q)
  have l₁ := congrArg Polynomial.natDegree e₁
  have l₂ := congrArg Polynomial.natDegree e₂
  rw [Polynomial.natDegree_neg] at l₁ l₂
  rw [← l₁, Polynomial.natDegree_mul hz (pow_ne_zero 2 hn),
    Polynomial.natDegree_mul hn hq, Polynomial.natDegree_mul nh (pow_ne_zero 2 hq),
    Polynomial.natDegree_pow, Polynomial.natDegree_pow, dh, hZ] at d₁
  rw [← l₂, Polynomial.natDegree_mul nh (pow_ne_zero 2 hq),
    Polynomial.natDegree_mul hn hq, Polynomial.natDegree_mul hz (pow_ne_zero 2 hn),
    Polynomial.natDegree_pow, Polynomial.natDegree_pow, dh, hZ] at d₂
  omega
```
