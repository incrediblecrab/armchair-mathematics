```lean
noncomputable def cutScale {R V : Type} [CommSemiring R] :
    MvPolynomial V R →+* Polynomial (MvPolynomial V R) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp (MvPolynomial.C : R →+* MvPolynomial V R))
    (fun v => Polynomial.monomial 1 (X v))

private theorem cutScale_C {R V : Type} [CommSemiring R] (a : R) :
    cutScale (C a : MvPolynomial V R) = Polynomial.C (C a) := by
  simp [cutScale]

private theorem cutScale_X {R V : Type} [CommSemiring R] (v : V) :
    cutScale (X v : MvPolynomial V R) = Polynomial.monomial 1 (X v) := by
  simp [cutScale]

private theorem cut_antidiagonal {u v d : ℕ} :
    (u, v) ∈ Finset.HasAntidiagonal.antidiagonal d ↔ u + v = d := by
  first
  | (simp; done)
  | exact Finset.HasAntidiagonal.mem_antidiagonal
  | exact Finset.Nat.mem_antidiagonal
  | exact Nat.mem_antidiagonal
  | exact?

private theorem cut_monomial_coeff {A : Type} [CommSemiring A]
    (a : A) (q : Polynomial A) {k d : ℕ} (hk : k ≤ d) :
    (Polynomial.monomial k a * q).coeff d = a * q.coeff (d - k) := by
  classical
  rw [Polynomial.coeff_mul]
  calc
    _ = (Polynomial.monomial k a).coeff k * q.coeff (d - k) := by
      apply Finset.sum_eq_single (k, d - k)
      · rintro ⟨u, v⟩ huv hne
        have hs := cut_antidiagonal.mp huv
        have hu : u ≠ k := by
          intro he
          exact hne (Prod.ext he (show v = d - k by omega))
        simp [Polynomial.coeff_monomial, hu, Ne.symm hu]
      · intro hn
        exact (hn (cut_antidiagonal.mpr (show k + (d - k) = d by omega))).elim
    _ = _ := by simp

private theorem cutScale_coeff {R V : Type} [CommSemiring R]
    (p : MvPolynomial V R) (d : ℕ) :
    cutScale ((cutScale p).coeff d) = Polynomial.monomial d ((cutScale p).coeff d) := by
  induction p using MvPolynomial.induction_on generalizing d with
  | C a =>
    cases d <;> simp [cutScale_C, Polynomial.coeff_C]
  | add p q hp hq =>
    simp only [map_add, Polynomial.coeff_add, hp, hq]
  | mul_X p v hp =>
    cases d with
    | zero =>
      simp [cutScale_X, Polynomial.coeff_mul, Polynomial.coeff_monomial]
    | succ d =>
      have hs : (cutScale (p * X v)).coeff (d + 1) = X v * (cutScale p).coeff d := by
        rw [map_mul, cutScale_X, mul_comm, cut_monomial_coeff _ _ (show 1 ≤ d + 1 by omega)]
        simp
      rw [hs, map_mul, cutScale_X, hp, Polynomial.monomial_mul_monomial, Nat.add_comm 1 d]

theorem balanced_slices_of_computes {R V : Type} [CommSemiring R]
    {p : MvPolynomial V R} {s : ℕ} (hp : Computes p s) (h : ℕ) (hh : 0 < h) :
    ∃ b : Fin s → MvPolynomial V R, ∀ d : ℕ, 2 * h ≤ d →
      ∃ c : Fin s × Fin h → MvPolynomial V R,
        (cutScale p).coeff d =
          ∑ j : Fin s × Fin h,
            (cutScale (b j.1)).coeff (h + j.2.val) *
              (cutScale (c j)).coeff (d - (h + j.2.val)) := by
  classical
  obtain ⟨l, hl, out, hout, heq⟩ := hp
  let gen : Fin s × Fin h → MvPolynomial V R :=
    fun j => (cutScale (l j.1.val)).coeff (h + j.2.val)
  let J : Ideal (MvPolynomial V R) := {
    carrier := {q | ∃ c : Fin s × Fin h → MvPolynomial V R, q = ∑ j, gen j * c j}
    zero_mem' := ⟨fun _ => 0, by simp⟩
    add_mem' := by
      rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
      exact ⟨fun j => a j + b j, by simp [mul_add, Finset.sum_add_distrib]⟩
    smul_mem' := by
      rintro a _ ⟨c, rfl⟩
      refine ⟨fun j => c j * a, ?_⟩
      change a * (∑ j, gen j * c j) = _
      rw [mul_comm a, Finset.sum_mul]
      simp only [mul_assoc] }
  have hgen (j : Fin s × Fin h) : gen j ∈ J := by
    refine ⟨fun i => if j = i then 1 else 0, ?_⟩
    simp [mul_ite]
  have hcut : ∀ i, i < s → ∀ t, h ≤ t → (cutScale (l i)).coeff t ∈ J := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro his t ht
      by_cases hm : t < 2 * h
      · have hj := hgen (⟨i, his⟩, ⟨t - h, by omega⟩)
        simpa only [gen, show h + (t - h) = t by omega] using hj
      rcases hl i his with ⟨v, hv⟩ | ⟨a, ha⟩ | ⟨u, hu, v, hv, hadd⟩ |
        ⟨u, hu, v, hv, hmul⟩
      · rw [hv, cutScale_X]
        simpa [Polynomial.coeff_monomial, show 1 ≠ t by omega, show t ≠ 1 by omega]
          using J.zero_mem
      · rw [ha, cutScale_C]
        simpa [Polynomial.coeff_C, show 0 ≠ t by omega, show t ≠ 0 by omega]
          using J.zero_mem
      · rw [hadd, map_add, Polynomial.coeff_add]
        exact J.add_mem (ih u hu (by omega) t ht) (ih v hv (by omega) t ht)
      · rw [hmul, map_mul, Polynomial.coeff_mul]
        apply J.sum_mem
        rintro ⟨a, b⟩ hab
        have hs := cut_antidiagonal.mp hab
        by_cases ha : h ≤ a
        · rw [mul_comm]
          exact J.mul_mem_left _ (ih u hu (by omega) a ha)
        · exact J.mul_mem_left _ (ih v hv (by omega) b (by omega))
  refine ⟨fun i => l i.val, ?_⟩
  intro d hd
  have he := hcut out hout d (by omega)
  rw [heq] at he
  obtain ⟨c, hc⟩ := he
  refine ⟨c, ?_⟩
  calc
    (cutScale p).coeff d = (cutScale ((cutScale p).coeff d)).coeff d := by
      rw [cutScale_coeff] <;> simp
    _ = (cutScale (∑ j, gen j * c j)).coeff d := by rw [hc]
    _ = ∑ j, (cutScale (gen j) * cutScale (c j)).coeff d := by
      first | (simp; done) | simp [Polynomial.finset_sum_coeff]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [gen]
      rw [cutScale_coeff]
      apply cut_monomial_coeff
      have := j.2.isLt
      omega
```
