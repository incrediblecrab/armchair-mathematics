```lean
namespace AdaptiveCube

-- The program sees the scaled answers X * y i, including at its query sites.
noncomputable def path {F I : Type} [Field F]
    (q : MvPolynomial I (Polynomial F)) (y : I → Polynomial F) : Polynomial F :=
  MvPolynomial.eval (fun i => y i * Polynomial.X) q

private def coord {F I : Type} [Field F] (i : I) : (I → F) →ₗ[F] F where
  toFun x := x i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem firstJet {F I : Type} [Field F] (q : MvPolynomial I (Polynomial F)) :
    ∃ c b : F, ∃ l : (I → F) →ₗ[F] F, ∀ y : I → Polynomial F,
      (path q y).coeff 0 = c ∧
      (path q y).coeff 1 = b + l (fun i => (y i).coeff 0) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C a =>
      exact ⟨a.coeff 0, a.coeff 1, 0, fun y => by simp [path]⟩
  | add p q ip iq =>
      obtain ⟨c, b, l, hl⟩ := ip
      obtain ⟨c', b', l', hl'⟩ := iq
      refine ⟨c + c', b + b', l + l', fun y => ?_⟩
      have ha : path (p + q) y = path p y + path q y := by
        simp only [path, map_add]
      constructor
      · simp only [ha, Polynomial.coeff_add, (hl y).1, (hl' y).1]
      · simp only [ha, Polynomial.coeff_add, (hl y).2, (hl' y).2, LinearMap.add_apply]
        abel
  | mul_X p i ip =>
      obtain ⟨c, b, l, hl⟩ := ip
      refine ⟨0, 0, c • coord i, fun y => ?_⟩
      have hm : path (p * X i) y = (path p y * y i) * Polynomial.X := by
        simp [path, mul_assoc]
      constructor
      · simp [hm]
      · rw [hm]
        change ((_ * Polynomial.X).coeff (0 + 1)) = _
        rw [Polynomial.coeff_mul_X]
        simp [Polynomial.coeff_mul, (hl y).1, coord]

noncomputable def corner {R : Type} [CommRing R] {r : ℕ}
    (e : Fin r → Bool) (x : Fin r → R) : R :=
  ∏ i, if e i then x i else 1 - x i

private theorem map_corner {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) {r : ℕ} (e : Fin r → Bool) (x : Fin r → R) :
    f (corner e x) = corner e (fun i => f (x i)) := by
  classical
  unfold corner
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro i _
  cases hi : e i <;> simp [hi]

private theorem corner_bit {F : Type} [Field F] {r : ℕ} (e w : Fin r → Bool) :
    corner e (fun i => if w i then (1 : F) else 0) = if e = w then 1 else 0 := by
  classical
  unfold corner
  by_cases h : e = w
  · subst w
    rw [if_pos rfl]
    apply Finset.prod_eq_one
    intro i _
    cases hi : e i <;> simp [hi]
  · rw [if_neg h]
    have hn : ¬ ∀ i, e i = w i := fun hall => h (funext hall)
    obtain ⟨i, hi⟩ := Classical.not_forall.mp hn
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    cases he : e i <;> cases hw : w i <;> simp_all

noncomputable def pairSum (F : Type) [Field F] {r : ℕ} (e d : Fin r → Bool) : F :=
  ∑ w : Fin r → Bool, corner e (fun i => if w i then (1 : F) else 0) *
    corner d (fun i => if w i then (1 : F) else 0)

private theorem pairSum_eq (F : Type) [Field F] {r : ℕ} (e d : Fin r → Bool) :
    pairSum F e d = if e = d then 1 else 0 := by
  classical
  simp only [pairSum, corner_bit]
  rw [Finset.sum_eq_single e]
  · by_cases h : e = d
    · subst d
      simp
    · simp [h, Ne.symm h]
  · intro w _ hw
    simp [Ne.symm hw]
  · simp

theorem adaptive_probe_lower_bound {F : Type} [Field F] {r m : ℕ}
    (sites : Fin m → Fin r → MvPolynomial (Fin m) (Polynomial F))
    (num den : MvPolynomial (Fin m) (Polynomial F))
    (hzero : path num 0 = 0) (hden : (path den 0).coeff 0 ≠ 0)
    (hexact : ∀ e d : Fin r → Bool, ∃ y : Fin m → Polynomial F,
      (∀ j, y j = corner e (fun i => path (sites j i) y) *
        corner d (fun i => path (sites j i) y)) ∧
      path num y = (Polynomial.C (pairSum F e d) * path den y) * Polynomial.X) :
    2 ^ r ≤ m := by
  classical
  have fixed (p : MvPolynomial (Fin m) (Polynomial F)) (y : Fin m → Polynomial F) :
      (path p y).coeff 0 = (path p 0).coeff 0 := by
    obtain ⟨_, _, _, h⟩ := firstJet p
    exact (h y).1.trans (h 0).1.symm
  obtain ⟨_, b, l, hl⟩ := firstJet num
  have hb : b = 0 := by
    have hv : (fun i : Fin m => ((0 : Fin m → Polynomial F) i).coeff 0) = 0 := by
      funext i
      simp
    have h := (hl 0).2
    rw [hzero, hv, map_zero, add_zero] at h
    simpa using h.symm
  let D : F := (path den 0).coeff 0
  let z (j : Fin m) (i : Fin r) : F := (path (sites j i) 0).coeff 0
  let L (e : Fin r → Bool) (j : Fin m) : F := corner e (z j)
  have gram (e d : Fin r → Bool) :
      l (L e * L d) = if e = d then D else 0 := by
    obtain ⟨y, hy, hout⟩ := hexact e d
    let cc : Polynomial F →+* F := Polynomial.constantCoeff
    have hv (j : Fin m) : (y j).coeff 0 = (L e * L d) j := by
      have hx : (fun i => cc (path (sites j i) y)) = z j :=
        funext fun i => fixed (sites j i) y
      change cc (y j) = corner e (z j) * corner d (z j)
      simp only [hy j, map_mul, map_corner, hx]
    have hc : ((Polynomial.C (pairSum F e d) * path den y) * Polynomial.X).coeff 1 =
        pairSum F e d * D := by
      change ((_ * Polynomial.X).coeff (0 + 1)) = _
      rw [Polynomial.coeff_mul_X]
      simp [Polynomial.coeff_mul, fixed den y, D]
    have h := (hl y).2
    rw [hout, hc, funext hv, hb, zero_add] at h
    rw [← h, pairSum_eq]
    by_cases he : e = d <;> simp [he]
  have hind : LinearIndependent F L := by
    apply Fintype.linearIndependent_iff.mpr
    intro k hk d
    have h : k d * D = 0 := by
      calc
        k d * D = ∑ i, k i * l (L i * L d) := by simp [gram, mul_ite]
        _ = l ((∑ i, k i • L i) * L d) := by
          simp [Finset.sum_mul, smul_mul_assoc, smul_eq_mul]
        _ = 0 := by rw [hk, zero_mul, map_zero]
    exact (mul_eq_zero.mp h).resolve_right hden
  simpa using hind.fintype_card_le_finrank

end AdaptiveCube
```
