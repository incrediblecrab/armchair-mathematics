```lean
namespace ProbeDecoder

noncomputable def decode {F A I : Type} [Field F] [AddCommGroup A] [Module F A]
    (obs : I → A →ₗ[F] F) (q : MvPolynomial I (Polynomial F)) (h : A) : Polynomial F :=
  MvPolynomial.eval (fun i => Polynomial.C (obs i h) * Polynomial.X) q

private theorem firstJet {F A I : Type} [Field F] [AddCommGroup A] [Module F A]
    (obs : I → A →ₗ[F] F) (q : MvPolynomial I (Polynomial F)) :
    ∃ c d : F, ∃ l : A →ₗ[F] F, ∀ h : A,
      (decode obs q h).coeff 0 = c ∧ (decode obs q h).coeff 1 = d + l h := by
  classical
  induction q using MvPolynomial.induction_on with
  | C a =>
      exact ⟨a.coeff 0, a.coeff 1, 0, fun h => by simp [decode]⟩
  | add p q ip iq =>
      obtain ⟨c, d, l, hl⟩ := ip
      obtain ⟨c', d', l', hl'⟩ := iq
      refine ⟨c + c', d + d', l + l', fun h => ?_⟩
      have hs : decode obs (p + q) h = decode obs p h + decode obs q h := by
        simp only [decode, map_add]
      constructor
      · simp only [hs, Polynomial.coeff_add, (hl h).1, (hl' h).1]
      · simp only [hs, Polynomial.coeff_add, (hl h).2, (hl' h).2, LinearMap.add_apply]
        abel
  | mul_X p i ip =>
      obtain ⟨c, d, l, hl⟩ := ip
      refine ⟨0, 0, c • obs i, fun h => ?_⟩
      have hm : decode obs (p * X i) h =
          (decode obs p h * Polynomial.C (obs i h)) * Polynomial.X := by
        simp [decode, mul_assoc]
      constructor
      · simp [hm]
      · rw [hm]
        change ((_ * Polynomial.X).coeff (0 + 1)) = _
        rw [Polynomial.coeff_mul_X, Polynomial.coeff_mul_C, (hl h).1]
        simp

theorem linearize {F A I : Type} [Field F] [AddCommGroup A] [Module F A]
    (obs : I → A →ₗ[F] F) (q : MvPolynomial I (Polynomial F))
    (hz : decode obs q 0 = 0) :
    ∃ l : A →ₗ[F] F, ∀ (h : A) (b : F),
      decode obs q h = Polynomial.C b * Polynomial.X → l h = b := by
  obtain ⟨c, d, l, hl⟩ := firstJet obs q
  have hd : d = 0 := by
    have hh := (hl 0).2
    rw [hz] at hh
    simpa using hh.symm
  refine ⟨l, fun h b hb => ?_⟩
  have hh := (hl h).2
  rw [hb] at hh
  simpa [hd, Polynomial.coeff_mul_X] using hh.symm

theorem nonlinear_cube_probe_dimension
    {F A I : Type} [Field F] [CommRing A] [Algebra F A] [FiniteDimensional F A]
    {r : ℕ} (z : Fin r → A) (obs : I → A →ₗ[F] F)
    (q : MvPolynomial I (Polynomial F)) (hz : decode obs q 0 = 0)
    (hexact : ∀ a b c : Fin r → F,
      decode obs q (∏ i, (algebraMap F A (a i) + algebraMap F A (b i) * z i +
        algebraMap F A (c i) * z i ^ 2)) =
      Polynomial.C (∑ w : Fin r → Bool, ∏ i, (a i + b i * (if w i then 1 else 0) +
        c i * (if w i then 1 else 0) ^ 2)) * Polynomial.X) :
    2 ^ r ≤ Module.finrank F A := by
  classical
  obtain ⟨readout, hread⟩ := linearize obs q hz
  let u (b : Bool) : F := if b then 0 else 1
  let v (b : Bool) : F := if b then 1 else -1
  let L (e : Fin r → Bool) : A :=
    ∏ i, (algebraMap F A (u (e i)) + algebraMap F A (v (e i)) * z i)
  have entry (s t w : Bool) :
      u s * u t + (u s * v t + v s * u t) * (if w then 1 else 0) +
        (v s * v t) * (if w then 1 else 0) ^ 2 =
      (if s = w ∧ t = w then 1 else 0) := by
    cases s <;> cases t <;> cases w <;> simp [u, v]
  have gram (e d : Fin r → Bool) :
      readout (L e * L d) = if e = d then 1 else 0 := by
    let a (i : Fin r) := u (e i) * u (d i)
    let b (i : Fin r) := u (e i) * v (d i) + v (e i) * u (d i)
    let c (i : Fin r) := v (e i) * v (d i)
    have hp : L e * L d =
        ∏ i, (algebraMap F A (a i) + algebraMap F A (b i) * z i +
          algebraMap F A (c i) * z i ^ 2) := by
      dsimp only [L]
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      simp only [a, b, c, map_mul, map_add]
      ring
    have row (w : Fin r → Bool) :
        (∏ i, if e i = w i ∧ d i = w i then (1 : F) else 0) =
        if w = e ∧ e = d then 1 else 0 := by
      by_cases hw : w = e ∧ e = d
      · obtain ⟨hwe, hed⟩ := hw
        subst w
        subst d
        simp
      · rw [if_neg hw]
        have hn : ¬ ∀ i, e i = w i ∧ d i = w i := by
          intro h
          exact hw ⟨funext (fun i => (h i).1.symm),
            funext (fun i => (h i).1.trans (h i).2.symm)⟩
        obtain ⟨i, hi⟩ := Classical.not_forall.mp hn
        exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
    rw [hp, hread _ _ (hexact a b c)]
    simp only [a, b, c, entry, row]
    by_cases he : e = d <;> simp [he]
  have hind : LinearIndependent F L := by
    apply Fintype.linearIndependent_iff.mpr
    intro k hk d
    calc
      k d = ∑ i, k i * readout (L i * L d) := by simp [gram, mul_ite]
      _ = readout ((∑ i, k i • L i) * L d) := by
        simp [Finset.sum_mul, smul_eq_mul]
      _ = 0 := by rw [hk, zero_mul, map_zero]
  simpa using hind.fintype_card_le_finrank

end ProbeDecoder
```
