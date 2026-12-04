```lean
open MvPolynomial

private theorem mixed_forward_ids {R : Type*} [CommRing R]
    (h k u v : R) (hk : h * k = 1) (hu : u * v = 1) :
    1 + ((u - 1) * u^4 * k^2) * (h * v^2)^2 = u ∧
    (h * v^2) * u^2 = h ∧ k * (h * v^2) * u = v := by
  refine ⟨?_, ?_, ?_⟩
  · calc
      _ = 1 + (u - 1) * (h*k)^2 * (u*v)^4 := by ring
      _ = u := by rw [hk, hu]; ring
  · calc
      _ = h * (u*v)^2 := by ring
      _ = h := by rw [hu]; ring
  · calc
      _ = v * (h*k) * (u*v) := by ring
      _ = v := by rw [hk, hu]; ring

private theorem mixed_backward_ids {R : Type*} [CommRing R]
    (h k y z d : R) (hk : h * k = 1) (hd : d = 1 + z*y^2) (hy : y*d^2 = h) :
    d * (k*y*d) = 1 ∧ h * (k*y*d)^2 = y ∧ (d-1)*d^4*k^2 = z := by
  have he : k * (y*d^2) = 1 := by rw [hy, mul_comm, hk]
  refine ⟨?_, ?_, ?_⟩
  · calc
      _ = k * (y*d^2) := by ring
      _ = 1 := he
  · calc
      _ = y * (h*k) * (k*(y*d^2)) := by ring
      _ = y := by rw [hk, he]; ring
  · have hs : d-1 = z*y^2 := by rw [hd]; ring
    calc
      _ = z * (k*(y*d^2))^2 := by rw [hs]; ring
      _ = z := by rw [he]; ring

private noncomputable def mixed_desc {K R B : Type*} [Field K] [CommRing R]
    [CommRing B] [Algebra K R] [Algebra K B] (H : R) (f : R →ₐ[K] B)
    (hf : f H = 0) : (R ⧸ Ideal.span {H}) →ₐ[K] B :=
  Ideal.Quotient.liftₐ (Ideal.span {H}) f (fun a ha => by
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp ha
    rw [hd, map_mul, hf, zero_mul])

private theorem mixed_desc_mk {K R B : Type*} [Field K] [CommRing R] [CommRing B]
    [Algebra K R] [Algebra K B] (H : R) (f : R →ₐ[K] B) (hf : f H = 0) (a : R) :
    mixed_desc H f hf (Ideal.Quotient.mkₐ K (Ideal.span {H}) a) = f a := by
  rfl

private theorem mixed_quot_ext {K B : Type*} [Field K] [CommRing B] [Algebra K B]
    {H : MvPolynomial (Fin 2) K}
    {f g : (MvPolynomial (Fin 2) K ⧸ Ideal.span {H}) →ₐ[K] B}
    (hi : ∀ i : Fin 2, f (Ideal.Quotient.mkₐ K (Ideal.span {H}) (X i)) =
      g (Ideal.Quotient.mkₐ K (Ideal.span {H}) (X i))) : f = g := by
  let p := Ideal.Quotient.mkₐ K (Ideal.span {H})
  have he : f.comp p = g.comp p := MvPolynomial.algHom_ext hi
  apply AlgHom.ext
  intro z
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mkₐ_surjective K (Ideal.span {H}) z
  exact DFunLike.congr_fun he a

-- Eliminate x=s from the generic section and take h=t-s² in K=ℂ(s,t).
-- The second quotient is the presentation K[u,v]/(uv-1) of K[u,u⁻¹].
theorem mixed_repeated_generic_curve {K : Type*} [Field K] (h : K) (hh : h ≠ 0) :
    ∃ e : (MvPolynomial (Fin 2) K ⧸ Ideal.span
        {X 0 * (1 + X 1 * X 0^2)^2 - C h}) ≃ₐ[K]
        (MvPolynomial (Fin 2) K ⧸ Ideal.span {X 0 * X 1 - 1}),
      e (Ideal.Quotient.mk _ (1 + X 1 * X 0^2)) = Ideal.Quotient.mk _ (X 0) := by
  let R := MvPolynomial (Fin 2) K
  let w : R := 1 + X 1 * X 0^2
  let H : R := X 0 * w^2 - C h
  let L : R := X 0 * X 1 - 1
  let p := Ideal.Quotient.mkₐ K (Ideal.span {H})
  let q := Ideal.Quotient.mkₐ K (Ideal.span {L})
  let y := p (X 0)
  let z := p (X 1)
  let u := q (X 0)
  let v := q (X 1)
  have hc : (C h : R) * C h⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hh, map_one]
  have hp : p H = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (Set.mem_singleton H))
  have hq : q L = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (Set.mem_singleton L))
  have hd : p w = 1 + z*y^2 := by simp only [w, y, z, map_add, map_one, map_mul, map_pow]
  have hy : y*(p w)^2 = p (C h) := by
    simpa only [H, y, map_sub, map_mul, map_pow, sub_eq_zero] using hp
  have huv : u*v = 1 := by
    simpa only [L, u, v, map_sub, map_mul, map_one, sub_eq_zero] using hq
  let V := p (C h⁻¹) * y * p w
  let Y := q (C h) * v^2
  let Z := (u-1) * u^4 * q (C h⁻¹)^2
  have A := mixed_backward_ids (p (C h)) (p (C h⁻¹)) y z (p w)
    (by rw [← map_mul, hc, map_one]) hd hy
  have B := mixed_forward_ids (q (C h)) (q (C h⁻¹)) u v
    (by rw [← map_mul, hc, map_one]) huv
  change p w * V = 1 ∧ p (C h) * V^2 = y ∧ (p w-1)*(p w)^4*p (C h⁻¹)^2 = z at A
  change 1 + Z*Y^2 = u ∧ Y*u^2 = q (C h) ∧ q (C h⁻¹)*Y*u = v at B
  let f : R →ₐ[K] R ⧸ Ideal.span {L} := aeval ![Y, Z]
  let g : R →ₐ[K] R ⧸ Ideal.span {H} := aeval ![p w, V]
  have f0 : f (X 0) = Y := aeval_X _ _
  have f1 : f (X 1) = Z := aeval_X _ _
  have g0 : g (X 0) = p w := aeval_X _ _
  have g1 : g (X 1) = V := aeval_X _ _
  have fC (a : K) : f (C a) = q (C a) := (f.commutes a).trans (q.commutes a).symm
  have gC (a : K) : g (C a) = p (C a) := (g.commutes a).trans (p.commutes a).symm
  have fw : f w = u := by
    change f (1 + X 1 * X 0^2) = u
    rw [map_add, map_one, map_mul, map_pow, f0, f1, B.1]
  have hf : f H = 0 := by
    change f (X 0 * w^2 - C h) = 0
    rw [map_sub, map_mul, map_pow, f0, fw, fC, B.2.1, sub_self]
  have hg : g L = 0 := by
    change g (X 0 * X 1 - 1) = 0
    rw [map_sub, map_mul, map_one, g0, g1, A.1, sub_self]
  let l := mixed_desc H f hf
  let r := mixed_desc L g hg
  have lp (a : R) : l (p a) = f a := mixed_desc_mk H f hf a
  have rq (a : R) : r (q a) = g a := mixed_desc_mk L g hg a
  have ld : l (p w) = u := (lp w).trans fw
  have ly : l y = Y := (lp _).trans f0
  have ru : r u = p w := (rq _).trans g0
  have rv : r v = V := (rq _).trans g1
  refine ⟨AlgEquiv.ofAlgHom l r ?_ ?_, ld⟩
  · apply mixed_quot_ext
    intro i
    fin_cases i
    · change l (r u) = u
      rw [ru, ld]
    · change l (r v) = v
      rw [rv]
      change l (p (C h⁻¹) * y * p w) = v
      rw [map_mul, map_mul, lp, fC, ly, ld, B.2.2]
  · apply mixed_quot_ext
    intro i
    fin_cases i
    · change r (l y) = y
      rw [ly]
      change r (q (C h) * v^2) = y
      rw [map_mul, map_pow, rq, gC, rv, A.2.1]
    · change r (l (p (X 1))) = z
      rw [lp, f1]
      change r ((u-1) * u^4 * q (C h⁻¹)^2) = z
      simp only [map_mul, map_sub, map_one, map_pow, ru, rq, gC]
      exact A.2.2
```
