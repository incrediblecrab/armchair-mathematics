```lean
open scoped Polynomial
open Polynomial

theorem modification_contraction {A R : Type*} [CommRing A] [CommRing R]
    (q : A[X] →+* R) (hq : Function.Surjective q) (a b d : A)
    (hd : d ∣ a) (hk : RingHom.ker q = Ideal.span {C a * X - C b}) :
    Ideal.span ({d, b} : Set A) =
      Ideal.comap (q.comp C) (Ideal.span {q (C d)}) := by
  let J := Ideal.span ({d, b} : Set A)
  have hm : C a * X - C b ∈ RingHom.ker q :=
    hk ▸ Ideal.subset_span (Set.mem_singleton _)
  change q (C a * X - C b) = 0 at hm
  rw [map_sub, sub_eq_zero] at hm
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro x hx
    change q (C x) ∈ Ideal.span {q (C d)}
    rcases Set.mem_insert_iff.mp hx with hx | hx
    · subst x
      exact Ideal.subset_span (Set.mem_singleton _)
    · obtain rfl := Set.mem_singleton_iff.mp hx
      obtain ⟨t, ht⟩ := hd
      apply Ideal.mem_span_singleton.mpr
      refine ⟨q (C t * X), ?_⟩
      rw [← hm, ht, map_mul C, mul_assoc, map_mul q]
  · intro x hx
    change q (C x) ∈ Ideal.span {q (C d)} at hx
    obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp hx
    obtain ⟨g, rfl⟩ := hq v
    have hg : C x - C d * g ∈ RingHom.ker q := by
      change q (C x - C d * g) = 0
      rw [map_sub, map_mul, hv, sub_self]
    rw [hk] at hg
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp hg
    have h := congrArg (Polynomial.eval (0 : A)) hs
    simp only [eval_sub, eval_mul, eval_C, eval_X, mul_zero, zero_sub, neg_mul] at h
    have he : x = d * g.eval 0 - b * s.eval 0 := by linear_combination h
    change x ∈ J
    rw [he]
    exact J.sub_mem
      (J.mul_mem_right _ (Ideal.subset_span (by simp : d ∈ ({d, b} : Set A))))
      (J.mul_mem_right _ (Ideal.subset_span (by simp : b ∈ ({d, b} : Set A))))

private theorem modification_inj_of_kernel {A R : Type*}
    [CommRing A] [IsDomain A] [CommRing R]
    (q : A[X] →+* R) {a b : A} (ha : a ≠ 0)
    (hk : RingHom.ker q = Ideal.span {C a * X - C b}) :
    Function.Injective (q.comp C) := by
  intro x y heq
  have hm : C (x - y) ∈ RingHom.ker q := by
    change q (C (x - y)) = 0
    rw [map_sub, map_sub, sub_eq_zero]
    exact heq
  rw [hk] at hm
  by_contra hn
  have hne : (C (x - y) : A[X]) ≠ 0 := C_ne_zero.mpr (sub_ne_zero.mpr hn)
  have hlo := Polynomial.natDegree_le_of_dvd (Ideal.mem_span_singleton.mp hm) hne
  rw [natDegree_C] at hlo
  have hone : (C a * (X : A[X])).natDegree = 1 := by
    rw [natDegree_mul (C_ne_zero.mpr ha) X_ne_zero]
    simp
  have hhi := Polynomial.natDegree_add_le (C a * X - C b) (C b)
  rw [sub_add_cancel, hone, natDegree_C, Nat.max_zero] at hhi
  omega

private theorem modification_clear_map {A R : Type*} [CommRing A] [CommRing R]
    (q : A[X] →+* R) (a b : A) (hab : q (C a) * q X = q (C b)) :
    ∀ p : A[X], ∃ m : ℕ, ∃ x : A, q (C a) ^ m * q p = q (C x) := by
  let j := q.comp (C : A →+* A[X])
  change j a * q X = j b at hab
  change ∀ p : A[X], ∃ m : ℕ, ∃ x : A, j a ^ m * q p = j x
  intro p
  induction p using Polynomial.induction_on' with
  | add p t hp ht =>
    obtain ⟨m, x, hx⟩ := hp
    obtain ⟨n, y, hy⟩ := ht
    refine ⟨m+n, a^n*x + a^m*y, ?_⟩
    simp only [map_add, map_mul, map_pow, ← hx, ← hy, pow_add]
    ring
  | monomial n c =>
    refine ⟨n, c*b^n, ?_⟩
    rw [← C_mul_X_pow_eq_monomial, map_mul q, map_pow q, map_mul j, map_pow j]
    change j a ^ n * (j c * q X ^ n) = j c * j b ^ n
    rw [← hab, mul_pow]
    ring

private theorem modification_factor_of_power {A : Type*} [CommRing A] [IsDomain A]
    {a : A} (ha : Prime a) (d : ℕ) :
    ∀ x y : A, x * y = a ^ d → ∃ k : ℕ, ∃ u : A, IsUnit u ∧ x = a ^ k * u := by
  induction d with
  | zero =>
    intro x y h
    have hu : IsUnit (x * y) := by rw [h, pow_zero]; exact isUnit_one
    exact ⟨0, x, isUnit_of_mul_isUnit_left hu, by simp⟩
  | succ d ih =>
    intro x y h
    have hd : a ∣ x * y := ⟨a ^ d, h.trans (pow_succ' a d)⟩
    rcases ha.dvd_or_dvd hd with ⟨v, hv⟩ | ⟨v, hv⟩
    · have he : v * y = a ^ d := mul_left_cancel₀ ha.ne_zero (calc
        a * (v * y) = x * y := by rw [hv, mul_assoc]
        _ = a * a ^ d := h.trans (pow_succ' a d))
      obtain ⟨k, u, hu, hk⟩ := ih v y he
      exact ⟨k + 1, u, hu, by rw [hv, hk, pow_succ', mul_assoc]⟩
    · have he : x * v = a ^ d := mul_left_cancel₀ ha.ne_zero (calc
        a * (x * v) = x * y := by rw [hv]; ring
        _ = a * a ^ d := h.trans (pow_succ' a d))
      exact ih x v he

theorem modification_irreducible_after_clearing {A R : Type*}
    [CommRing A] [IsDomain A] [CommRing R] [IsDomain R]
    (j : A →+* R) (hj : Function.Injective j) {a : A} (ha : Prime a)
    (hnu : ¬ IsUnit (j a))
    (clear : ∀ r : R, ∃ m : ℕ, ∃ x : A, j a ^ m * r = j x) :
    Irreducible (j a) := by
  have hn : j a ≠ 0 := fun h => ha.ne_zero (hj (h.trans (map_zero j).symm))
  refine irreducible_iff.mpr ⟨hnu, ?_⟩
  intro p q hpq
  obtain ⟨m, x, hx⟩ := clear p
  obtain ⟨n, y, hy⟩ := clear q
  have hxy : x * y = a ^ (m + n + 1) := by
    apply hj
    rw [map_mul, map_pow, ← hx, ← hy]
    calc
      _ = j a ^ (m + n) * (p * q) := by rw [pow_add]; ring
      _ = _ := by rw [← hpq, pow_succ]
  obtain ⟨k, u, hu, hk⟩ := modification_factor_of_power ha _ x y hxy
  have he : j a ^ m * p = j a ^ k * j u := by rw [hx, hk, map_mul, map_pow]
  by_cases hkm : k ≤ m
  · have hc : j a ^ (m - k) * p = j u := by
      apply mul_left_cancel₀ (pow_ne_zero k hn)
      rwa [← mul_assoc, ← pow_add, show k + (m - k) = m by omega]
    have hunit : IsUnit (j a ^ (m - k) * p) := by rw [hc]; exact hu.map j
    exact Or.inl (isUnit_of_mul_isUnit_right hunit)
  · have hd : j a ∣ p := by
      refine ⟨j a ^ (k - m - 1) * j u, ?_⟩
      apply mul_left_cancel₀ (pow_ne_zero m hn)
      calc
        _ = j a ^ k * j u := he
        _ = j a ^ (m + 1 + (k - m - 1)) * j u :=
          congrArg (fun t : ℕ => j a ^ t * j u) (by omega)
        _ = _ := by rw [pow_add, pow_succ]; ring
    obtain ⟨v, hv⟩ := hd
    have hone : (1 : R) = v * q := mul_left_cancel₀ hn (calc
      j a * 1 = p * q := by simpa only [mul_one] using hpq
      _ = j a * (v * q) := by rw [hv, mul_assoc])
    have hunit : IsUnit (v * q) := by rw [← hone]; exact isUnit_one
    exact Or.inr (isUnit_of_mul_isUnit_right hunit)

theorem modification_one_factor {A ι : Type*} [CommRing A] [IsDomain A] [Algebra ℂ A]
    (a b : A) (ha : Prime a)
    (e : (A[X] ⧸ Ideal.span {C a * X - C b}) ≃ₐ[ℂ] MvPolynomial ι ℂ) :
    Prime (e (Ideal.Quotient.mk _ (C a))) ∧ (Ideal.span ({a, b} : Set A)).IsPrime := by
  let I : Ideal A[X] := Ideal.span {C a * X - C b}
  let q := e.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ I)
  let j := q.comp (Polynomial.CAlgHom : A →ₐ[ℂ] A[X])
  have hq : Function.Surjective q := e.surjective.comp (Ideal.Quotient.mkₐ_surjective ℂ I)
  have hk : RingHom.ker q.toRingHom = I := by
    ext p
    change e (Ideal.Quotient.mk I p) = 0 ↔ p ∈ I
    rw [← map_zero e, e.injective.eq_iff, Ideal.Quotient.eq_zero_iff_mem]
  have hj : Function.Injective j := modification_inj_of_kernel q.toRingHom ha.ne_zero hk
  have hnu : ¬ IsUnit (j a) := by
    intro hu
    obtain ⟨ht, hd⟩ := MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp hu
    let t : ℂ := (j a).coeff 0
    have he : j a = MvPolynomial.C t := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hd
    have he' : a = algebraMap ℂ A t := hj (he.trans (j.commutes t).symm)
    exact ha.not_unit (he' ▸ ht.map (algebraMap ℂ A))
  have hrel : q (C a) * q X = q (C b) := by
    have hm : C a * X - C b ∈ RingHom.ker q.toRingHom :=
      hk ▸ Ideal.subset_span (Set.mem_singleton _)
    change q (C a * X - C b) = 0 at hm
    simpa only [map_sub, map_mul, sub_eq_zero] using hm
  have hir : Irreducible (j a) := by
    apply modification_irreducible_after_clearing j.toRingHom hj ha hnu
    intro r
    obtain ⟨p, rfl⟩ := hq r
    exact modification_clear_map q.toRingHom a b hrel p
  have hp : Prime (q (C a)) := hir.prime
  refine ⟨hp, ?_⟩
  rw [modification_contraction q.toRingHom hq a b a dvd_rfl hk]
  letI : (Ideal.span {q (C a)}).IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  infer_instance
```
