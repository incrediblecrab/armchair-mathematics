```lean
open scoped Polynomial

private inductive SEsum {k R : Type*} [Field k] [CommRing R] [Algebra k R]
    (D : Derivation k R R) (H : R) : R → Prop
  | zero : SEsum D H 0
  | eigen {x : R} (a : k) (hx : D x = a • x) (hd : ¬ H ∣ x) : SEsum D H x
  | add {x y : R} : SEsum D H x → SEsum D H y → SEsum D H (x + y)

private theorem se_sum_mul {k R : Type*} [Field k] [CommRing R] [Algebra k R]
    {D : Derivation k R R} {H : R} (hp : Prime H) {x y : R}
    (hx : SEsum D H x) (hy : SEsum D H y) : SEsum D H (x*y) := by
  induction hx with
  | zero => rw [zero_mul]; exact .zero
  | @eigen x a hax hdx =>
    induction hy with
    | zero => rw [mul_zero]; exact .zero
    | @eigen y b hby hdy =>
      apply SEsum.eigen (a+b)
      · rw [Derivation.leibniz, hax, hby, add_smul]
        simp only [smul_eq_mul, Algebra.smul_def]
        change x * (algebraMap k R b * y) + y * (algebraMap k R a * x) =
          algebraMap k R a * (x*y) + algebraMap k R b * (x*y)
        ring
      · exact fun hd => (hp.dvd_or_dvd hd).elim hdx hdy
    | add _ _ ihu ihv => rw [mul_add]; exact .add ihu ihv
  | add _ _ ihu ihv => rw [add_mul]; exact .add ihu ihv

theorem se_prime_divides_eigengenerator
    {k R : Type*} [Field k] [CommRing R] [IsDomain R] [Algebra k R]
    (D : Derivation k R R) (H : R) (hp : Prime H) (lam : k) (hH : D H = lam • H)
    (hdiv : ∀ z : R, D z = lam • z → H ∣ z)
    (S : Set R) (hgen : Algebra.adjoin k S = ⊤)
    (heig : ∀ x ∈ S, ∃ a : k, D x = a • x) :
    ∃ x ∈ S, H ∣ x := by
  classical
  by_contra hnone
  have hn (x : R) (hx : x ∈ S) : ¬ H ∣ x := fun hd => hnone ⟨x, hx, hd⟩
  have build (z : R) (hz : z ∈ Algebra.adjoin k S) : SEsum D H z := by
    induction hz using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨a, ha⟩ := heig x hx
      exact .eigen a ha (hn x hx)
    | algebraMap a =>
      by_cases ha : a = 0
      · rw [ha, map_zero]; exact .zero
      · apply SEsum.eigen (0 : k) (by simp)
        exact fun hd => hp.not_unit
          (isUnit_of_dvd_unit hd ((isUnit_iff_ne_zero.mpr ha).map (algebraMap k R)))
    | add _ _ _ _ hx hy => exact .add hx hy
    | mul _ _ _ _ hx hy => exact se_sum_mul hp hx hy
  let E : k[X] →ₐ[k] Module.End k R := Polynomial.aeval D.toLinearMap
  have eC (a : k) (x : R) : E (Polynomial.C a) x = a • x := by
    rw [show E (Polynomial.C a) = algebraMap k (Module.End k R) a from E.commutes a]
    rfl
  have eX : E Polynomial.X = D.toLinearMap := Polynomial.aeval_X _
  have subOp (a : k) (x : R) :
      E (Polynomial.X - Polynomial.C a) x = D x - a • x := by
    rw [map_sub, eX]
    change D x - E (Polynomial.C a) x = _
    rw [eC]
  have mulOp (p q : k[X]) (x : R) : E (p*q) x = E p (E q x) := by
    rw [map_mul] <;> rfl
  have separate (z : R) (hz : SEsum D H z) :
      ∃ p : k[X], E p z = 0 ∧ ∃ c : k, c ≠ 0 ∧ E p H = c • H := by
    induction hz with
    | zero =>
      exact ⟨1, map_zero _, 1, one_ne_zero, by rw [map_one, one_smul]; rfl⟩
    | @eigen x a hx hdx =>
      have hne : lam ≠ a := by
        intro he
        exact hdx (hdiv x (by simpa only [he] using hx))
      refine ⟨Polynomial.X - Polynomial.C a, ?_, lam-a, sub_ne_zero.mpr hne, ?_⟩
      · rw [subOp, hx, sub_self]
      · rw [subOp, hH, sub_smul]
    | @add x y _ _ ihx ihy =>
      obtain ⟨p, hpx, c, hc, hpH⟩ := ihx
      obtain ⟨q, hqy, d, hd, hqH⟩ := ihy
      refine ⟨p*q, ?_, d*c, mul_ne_zero hd hc, ?_⟩
      · have hx : E (p*q) x = 0 := by rw [mul_comm p q, mulOp, hpx, map_zero]
        rw [map_add, hx, mulOp, hqy, map_zero, zero_add]
      · rw [mulOp, hqH, map_smul, hpH, smul_smul]
  obtain ⟨p, hz, c, hc, hscale⟩ := separate H (build H (by rw [hgen]; trivial))
  exact (smul_ne_zero hc hp.ne_zero) (hscale.symm.trans hz)

open MvPolynomial

theorem se_affine_coordinate {n : ℕ} {G : MvPolynomial (Fin n) ℂ}
    (hG : IsCoordinate n G) (a t : ℂ) (ha : a ≠ 0) :
    IsCoordinate n (C a * G + C t) := by
  obtain ⟨φ, i, hi⟩ := hG
  let R := MvPolynomial (Fin n) ℂ
  let f (u v : ℂ) : R →ₐ[ℂ] R := aeval (fun j => C u * X j + C v)
  have fx (u v : ℂ) (j : Fin n) : f u v (X j) = C u * X j + C v := aeval_X _ _
  have fc (u v c : ℂ) : f u v (C c) = C c := (f u v).commutes c
  have comp_id (u v w z : ℂ) (h₁ : w*u = 1) (h₂ : w*v+z = 0) :
      (f u v).comp (f w z) = AlgHom.id ℂ R := by
    apply MvPolynomial.algHom_ext
    intro j
    change f u v (f w z (X j)) = X j
    rw [fx, map_add, map_mul, fc, fx, fc]
    calc
      _ = C (w*u) * X j + C (w*v+z) := by rw [map_add, map_mul, map_mul]; ring
      _ = X j := by rw [h₁, h₂, map_one, map_zero, one_mul, add_zero]
  let v := -(a⁻¹*t)
  have hl := comp_id a t a⁻¹ v (inv_mul_cancel₀ ha) (add_neg_cancel _)
  have hr := comp_id a⁻¹ v a t (mul_inv_cancel₀ ha) (by
    simp [v, ← mul_assoc, mul_inv_cancel₀ ha])
  let σ := AlgEquiv.ofAlgHom (f a t) (f a⁻¹ v) hl hr
  refine ⟨σ.trans φ, i, ?_⟩
  change φ (f a t (X i)) = _
  rw [fx, map_add, map_mul, hi]
  have hc (z : ℂ) : φ (C z) = C z := φ.commutes z
  rw [hc, hc]

theorem se_coordinate_of_dividing_eigen_coordinate {n : ℕ}
    (F G : MvPolynomial (Fin n) ℂ) (t : ℂ)
    (hn : ¬ IsUnit (F - C t)) (hG : IsCoordinate n G) (hd : F - C t ∣ G) :
    IsCoordinate n F := by
  obtain ⟨φ, i, hi⟩ := hG
  have hir : Irreducible G := hi ▸
    (MulEquiv.irreducible_iff φ).mpr (prime_X (R := ℂ) (i := i)).irreducible
  obtain ⟨b, hb⟩ := hd
  have hu := (hir.isUnit_or_isUnit hb).resolve_left hn
  obtain ⟨hc, hdeg⟩ := isUnit_iff_totalDegree_of_isReduced.mp hu
  let a := b.coeff 0
  have hba : b = C a := totalDegree_eq_zero_iff_eq_C.mp hdeg
  have ha : a ≠ 0 := isUnit_iff_ne_zero.mp hc
  have he : C a⁻¹ * G + C t = F := by
    rw [hb, hba, mul_left_comm, ← map_mul, inv_mul_cancel₀ ha, map_one, mul_one, sub_add_cancel]
  exact he ▸ se_affine_coordinate ⟨φ, i, hi⟩ a⁻¹ t (inv_ne_zero ha)
```
