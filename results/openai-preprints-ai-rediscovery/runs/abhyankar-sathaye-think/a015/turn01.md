```lean
open MvPolynomial

/-- An explicit family for the quotient half of a counterexample search.
For `p = yu + z²`, `v = xz + yp`, and `w = x²u - 2xzp - yp²`, take
`F = y + x Q(x,v,w)` with `Q` in `(x,v,w)`. The two inverse maps below
are polynomial even at `x = 0`; no cancellation in the quotient is assumed. -/
set_option maxHeartbeats 3000000 in
theorem venereau_zero_constant_polynomial_quotient
    (A B D : MvPolynomial (Fin 3) ℂ) :
    let x : MvPolynomial (Fin 4) ℂ := X 0
    let y : MvPolynomial (Fin 4) ℂ := X 1
    let z : MvPolynomial (Fin 4) ℂ := X 2
    let u : MvPolynomial (Fin 4) ℂ := X 3
    let p := y * u + z^2
    let v := x * z + y * p
    let w := x^2 * u - 2 * x * z * p - y * p^2
    let t : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] MvPolynomial (Fin 4) ℂ :=
      aeval ![x, v, w]
    QuotientIsPolynomialRing 4 (y + x * (x * t A + v * t B + w * t D)) := by
  intro x y z u p v w t
  let R := MvPolynomial (Fin 4) ℂ
  let S := MvPolynomial (Fin 3) ℂ
  let Q : R := x * t A + v * t B + w * t D
  let F : R := y + x * Q
  let I : Ideal R := Ideal.span {F}
  change Nonempty ((R ⧸ I) ≃ₐ[ℂ] S)

  have tuple3 {M N : Type} [CommRing M] [CommRing N] [Algebra ℂ M] [Algebra ℂ N]
      (g : M →ₐ[ℂ] N) (a b c : M) :
      g.comp (aeval ![a,b,c]) = aeval ![g a,g b,g c] := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, aeval_X]
    fin_cases i <;> rfl

  let X' : S := X 0
  let Z' : S := X 1
  let U' : S := X 2
  let W' := X' * U' - 2 * Z'^3
  let t' : S →ₐ[ℂ] S := aeval ![X', X' * Z', X' * W']
  let H' := t' A + Z' * t' B + W' * t' D
  let Q' := X' * H'
  let p' := Z'^2 - Q' * W'
  let y' := -(X' * Q')
  let z' := Z' + Q' * p'
  let u' := U' - 2 * Z' * H' * W' + H' * p'^2
  let f : R →ₐ[ℂ] S := aeval ![X', y', z', u']
  have fx : f x = X' := aeval_X _ _
  have fy : f y = y' := aeval_X _ _
  have fz : f z = z' := aeval_X _ _
  have fu : f u = u' := aeval_X _ _
  have fp : f p = p' := by
    change f (y * u + z^2) = _
    simp only [map_add, map_mul, map_pow, fy, fu, fz]
    dsimp only [y', u', z', p', Q', W']
    ring
  have fv : f v = X' * Z' := by
    change f (x * z + y * p) = _
    simp only [map_add, map_mul, fx, fz, fy, fp, z', y']
    ring
  have fw : f w = X' * W' := by
    change f (x^2 * u - 2 * x * z * p - y * p^2) = _
    simp only [map_sub, map_pow, map_mul, map_ofNat, fx, fu, fz, fp, fy]
    dsimp only [u', z', y', p', Q', W']
    ring
  have ft : f.comp t = t' := by
    change f.comp (aeval ![x,v,w]) = aeval ![X',X' * Z',X' * W']
    rw [tuple3, fx, fv, fw]
  have ftval (a : S) : f (t a) = t' a := DFunLike.congr_fun ft a
  have fQ : f Q = Q' := by
    simp only [Q, map_add, map_mul, fx, fv, fw, ftval, Q', H']
    ring
  have fF : f F = 0 := by
    simp only [F, map_add, map_mul, fy, fx, fQ, y', neg_add_cancel]
  have kills (r : R) (hr : r ∈ I) : f r = 0 := by
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp hr
    rw [hd, map_mul, fF, zero_mul]
  let π := Ideal.Quotient.mkₐ ℂ I
  let l := Ideal.Quotient.liftₐ I f kills
  have hl (r : R) : l (π r) = f r :=
    DFunLike.congr_fun (Ideal.Quotient.liftₐ_comp I f kills) r

  have rel : π y = -(π x * π Q) := by
    have h : π F = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton F))
    change π (y + x * Q) = 0 at h
    rw [map_add, map_mul] at h
    linear_combination h
  let Z := π z - π Q * π p
  let W := π x * π u - 2 * π z * π p + π Q * (π p)^2
  let H := π (t A) + Z * π (t B) + W * π (t D)
  let U := π u + 2 * Z * H * W - H * (π p)^2
  have ev : π v = π x * Z := by
    change π (x * z + y * p) = _
    simp only [map_add, map_mul, rel, Z]
    ring
  have ew : π w = π x * W := by
    change π (x^2 * u - 2 * x * z * p - y * p^2) = _
    simp only [map_sub, map_mul, map_pow, map_ofNat, rel, W]
    ring
  have eQ : π Q = π x * H := by
    simp only [Q, map_add, map_mul, ev, ew, H]
    ring
  have ep : π p = Z^2 - π Q * W := by
    calc
      π p = π y * π u + (π z)^2 := by simp only [p, map_add, map_mul, map_pow]
      _ = _ := by rw [rel]; dsimp only [Z, W]; ring
  have eW : W = π x * U - 2 * Z^3 := by
    calc
      W = π x * π u - 2 * Z * π p - π Q * (π p)^2 := by
        dsimp only [W, Z]
        ring
      _ = _ := by
        dsimp only [U]
        have he := ep
        rw [eQ] at he ⊢
        linear_combination -(2 * Z) * he

  let s : S →ₐ[ℂ] (R ⧸ I) := aeval ![π x, Z, U]
  have sx : s X' = π x := aeval_X _ _
  have sz : s Z' = Z := aeval_X _ _
  have su : s U' = U := aeval_X _ _
  have sW : s W' = W := by
    simpa only [W', map_sub, map_mul, map_pow, map_ofNat, sx, sz, su] using eW.symm
  have st : s.comp t' = π.comp t := by
    change s.comp (aeval ![X',X' * Z',X' * W']) = π.comp (aeval ![x,v,w])
    simp only [tuple3, map_mul, sx, sz, sW, ev, ew]
  have stval (a : S) : s (t' a) = π (t a) := DFunLike.congr_fun st a
  have sH : s H' = H := by
    simp only [H', H, map_add, map_mul, stval, sz, sW]
  have sQ : s Q' = π Q := by
    simpa only [Q', map_mul, sx, sH] using eQ.symm
  have sp : s p' = π p := by
    simpa only [p', map_sub, map_mul, map_pow, sz, sQ, sW] using ep.symm
  have sf : s.comp f = π := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · exact (congrArg s fx).trans sx
    · change s (f y) = π y
      rw [fy]
      simpa only [y', map_neg, map_mul, sx, sQ] using rel.symm
    · change s (f z) = π z
      rw [fz]
      simp only [z', map_add, map_mul, sz, sQ, sp, Z] <;> ring
    · change s (f u) = π u
      rw [fu]
      simp only [u', map_add, map_sub, map_mul, map_pow, map_ofNat, su, sz, sH, sW, sp, U] <;>
        ring

  have lZ : l Z = Z' := by
    simp only [Z, map_sub, map_mul, hl, fz, fQ, fp, z'] <;> ring
  have lW : l W = W' := by
    apply mul_left_cancel₀ (show X' ≠ 0 from X_ne_zero _)
    simpa only [map_mul, hl, fx, fw] using (congrArg l ew).symm
  have lU : l U = U' := by
    apply mul_left_cancel₀ (show X' ≠ 0 from X_ne_zero _)
    have he := congrArg l eW
    simp only [map_sub, map_mul, map_pow, map_ofNat, lW, lZ, hl, fx, W'] at he
    linear_combination -he
  refine ⟨AlgEquiv.ofAlgHom l s ?_ ?_⟩
  · apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · exact (congrArg l sx).trans ((hl x).trans fx)
    · exact (congrArg l sz).trans lZ
    · exact (congrArg l su).trans lU
  · apply AlgHom.ext
    intro a
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ I a
    change s (l (π r)) = π r
    rw [hl]
    exact DFunLike.congr_fun sf r
```
