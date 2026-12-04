```lean
open scoped Polynomial

theorem exchange_mate_affine {A : Type*} [CommRing A] [IsDomain A]
    (y z : A[X]) (hny : ¬ IsUnit y) (hyz : y ∣ z)
    (hs : Function.Surjective (Polynomial.eval₂AlgHom
      (Polynomial.aeval y : A[X] →ₐ[A] A[X]) z (fun _ => Commute.all _ _))) :
    ∃ a c : A, IsUnit c ∧ Polynomial.X = y * Polynomial.C c + Polynomial.C a := by
  let b : A[X] →ₐ[A] A[X] := Polynomial.aeval y
  let q := Polynomial.eval₂AlgHom b z (fun _ => Commute.all _ _)
  have bX : b Polynomial.X = y := Polynomial.aeval_X _
  have bC (a : A) : b (Polynomial.C a) = Polynomial.C a := b.commutes a
  have qX : q Polynomial.X = z := by simp [q, Polynomial.eval₂AlgHom_apply]
  have qC (p : A[X]) : q (Polynomial.C p) = b p := by
    simp [q, Polynomial.eval₂AlgHom_apply]
  obtain ⟨r, hr⟩ := hs Polynomial.X
  change q r = Polynomial.X at hr
  have h₁ := congrArg q (Polynomial.X_mul_divX_add r)
  rw [map_add, map_mul, qX, qC, hr] at h₁
  have h₂ := congrArg b (Polynomial.X_mul_divX_add (r.coeff 0))
  rw [map_add, map_mul, bX, bC] at h₂
  let a := (r.coeff 0).coeff 0
  obtain ⟨v, hv⟩ := hyz
  have hd : y ∣ Polynomial.X - Polynomial.C a := by
    refine ⟨v * q r.divX + b (r.coeff 0).divX, ?_⟩
    rw [← h₁, ← h₂, hv]
    dsimp only [a]
    ring
  have hi : Irreducible (Polynomial.X - Polynomial.C a) := by
    first | exact Polynomial.irreducible_X_sub_C a
          | exact (Polynomial.prime_X_sub_C a).irreducible
          | exact?
  obtain ⟨d, hd⟩ := hd
  obtain ⟨c, hc, rfl⟩ := Polynomial.isUnit_iff.mp
    ((hi.isUnit_or_isUnit hd).resolve_left hny)
  exact ⟨a, c, hc, sub_eq_iff_eq_add.mp hd⟩
```
