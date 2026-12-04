Neither `answer_P` nor `answer_notP` is proved. P is affine-space cancellation over ℂ, open already for n=3. Put R=ℂ^[n+1], s=e(w), D=e(∂/∂w)e⁻¹. Then D is locally nilpotent, Ds=1, and e(A)=ker D≅R/(s). Conversely, a locally nilpotent derivation with slice gives R=(ker D)[s]. Thus polynomiality of the kernel is equivalent to s being a coordinate. Ruling out a proposed slice is not a counterexample.

New restricted result (informal proof complete): in R=ℂ[x,y,z₁,…,zₘ], m≥1, a cylinder slice s=xᵈy+F(x,z), d≥1, is a coordinate if g(z)=F(0,z) has degree ≤2. There is no bound on deg F. Transport w↦w+T and its inverse across e, fixing T. Their substitution identities spread to a finitely generated ℤ-subalgebra B⊂ℂ containing 1/2 and any prescribed finite coefficient set. B admits an odd finite-field reduction. For every finite-field map B→K, specializing T=c gives a bijection between the reduced zero and c fibers of s.

Write g=a+bᵀz+½zᵀHz with H symmetric. If b=Hu over ℂ, include u and the coefficients of H,b,a,F in B before reduction. Injectivity into ℂ preserves the identities over B; no rank-preserving reduction is needed. Over an odd residue field of size q, let N_c=#g⁻¹(c). For x≠0, each (x,z) determines one y; for x=0 each solution z gives q choices. Thus #s⁻¹(c)=(q−1)qᵐ+qN_c. Uniformity gives N_c=q^(m−1), hence q^(2m−1) ordered collisions of g. Counting instead by h=z′−z, the collision equation is (Hh)ᵀz+bᵀh+½hᵀHh=0. It has q^(m−1) solutions if Hh≠0 and qᵐ otherwise, since b=Hu. The excess over q^(2m−1) is |ker H|(qᵐ−q^(m−1))>0. Therefore b∉im H over ℂ.

By symmetry im H=(ker H)⊥, so choose v∈ker H with bᵀv=1. On a complement to ℂv, g(z′+tv)=g(z′)+t; replacing t by Z=g is invertible. Now over R₀=ℂ[x,z′], write F=P(Z)=Z+xr(Z). Set Q₀=0, Qⱼ₊₁(W)=W−xr(Qⱼ(W)). Inductively P(Qⱼ(W))≡W and Qⱼ(P(Z))≡Z modulo xʲ: Qⱼ₊₁−Qⱼ=W−P(Qⱼ), and polynomial differences preserve divisibility, with the outer x gaining one power in each congruence. For Q=Q_d the coordinates are S=P(Z)+xᵈy, U=(Z−Q(S))/xᵈ; the inverse is Z=Q(S)+xᵈU, y=(S−P(Q(S)+xᵈU))/xᵈ. The congruences make both quotients polynomial, and substitution verifies the inverses. Since S=s, A≅R/(s)≅R₀[U]=ℂ^[m+1].

Lean evidence from this report: turn 3 `SliceCounting.uniform_quadratic_has_radical_shift`; turn 5 `slice_fiber_count`, `uniform_restriction`; turn 9 `SliceLift.rectify_of_mod_inverse`, `rectify_identity_mod_parameter`; turn 19 `SliceResidue`, `SliceSpread`. Each block reportedly exited 0. The restricted theorem was not compiled: coefficient and matrix transport, the z-chart, lift and descent remain to be composed. The most useful declaration to recover is quoted exactly below. Its three supporting declarations are absent from the supplied verified library, so the excerpt alone is not a library-ready addition; recover turn 19 with its helpers.

```lean
theorem cylinder_uniform_spread {ι A : Type} [Fintype ι] [DecidableEq ι]
    [CommRing A] [Algebra ℂ A]
    (e : Polynomial A ≃ₐ[ℂ] MvPolynomial ι ℂ) (extra : Finset ℂ) :
    ∃ B : Subalgebra ℤ ℂ, B.FG ∧ (∀ a ∈ extra, a ∈ B) ∧ (2 : ℂ)⁻¹ ∈ B ∧
      ∃ p : MvPolynomial ι B, map B.val.toRingHom p = e Polynomial.X ∧
        (∃ (K : Type) (_ : Field K) (_ : Finite K) (_ : B →+* K), (2 : K) ≠ 0) ∧
        ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (f : B →+* K) (c : K),
          (∑ x : ι → K, if aeval x (map f p) = c then (1 : ℕ) else 0) =
            ∑ x : ι → K, if aeval x (map f p) = 0 then 1 else 0 := by
  obtain ⟨B, hB, he, hh, p, hp, hcert⟩ := cylinder_translation_spreads e extra
  refine ⟨B, hB, he, hh, p, hp, SliceResidue.exists_odd_reduction B hB hh, ?_⟩
  intro K _ _ _ f c
  obtain ⟨E, hfix, hmove⟩ := hcert K f
  exact uniform_of_translation_certificate (map f p) E hfix hmove c
```

Earlier verified positives: `cancellation_of_quadratic_slice` and `cancellation_of_quadratic_plus_univariate_slice` cover s=q+f(ℓ), deg q≤2, ℓ linear, f arbitrary. The chain rule gives ∑D(xᵢ)∂ᵢs=1. In this shape the symmetric affine gradient plus f′(ℓ)ℓ admits a constant direction with derivative 1: otherwise separation and a scalar root over ℂ yield a critical point. A shear rectifies s. Shape is not automatic: the coordinate x+(y+x²)² has no such constant direction in the displayed chart; its quartic forces ℓ proportional to x, inconsistent with the cubic 2x²y.

Earlier fixed-base reduction: turn 14 reportedly compiled `cancellation_over_fixed_base` for a domain B containing ℚ: A[w]≅B[x,y] over B implies A≅B[h]. For D=p∂ₓ+q∂ᵧ the Jacobian bracket identity and induction on w-degree force divergence zero (otherwise all brackets vanish, contradicting J(x,y)=1). Integrate hₓ=−q,hᵧ=p; J(s,h)=1. For invariant f, J(s,f) is invariant of smaller degree when nonzero. Integration and induction give f∈B[h]; repeated J(s,−) proves h transcendental. Turn 19 of that investigation reported deg h=1+max(deg p,deg q) and `hamiltonian_degree_divides_invariant_degree`. Turn 18 reported `P_iff_fixed_plane_charts` conditional on the relative theorem, and n=0 separately. For n=m+1 seek m invariants in one ambient coordinate system; n=3 needs a simultaneous pair, not just independence. Recover `pv`, `pv_cylinder`, `plane_cylinder_divergence`, `plane_kernel_of_div_free_slice`, `pc_extract` before library admission.

Negative route: Koras–Russell B_d=ℂ[x,y,z,t]/(x+xᵈy+z²+t³), d≥2, is nonpolynomial by ML(B_d)=ℂ[x], but no polynomial cylinder is known here. For hypothetical images p,q,r,k, the prior informal obstruction gives deg p≥4 and max(2 deg r,3 deg k)≥4d+1. The chord argument uses two double roots to force vanishing on a chord for deg p≤3, then a tangent-plane and cubic-fiber contradiction; it stops at degree four. Verified `kr_line_degree_bound` gives 4d+1≤3M for the univariate relation with deg p≥4, deg q≥1 and deg p,r,k≤M.

Bounded search: T_b bounds degrees of s,D(xᵢ) and requires Dᵇ(xᵢ)=0. E_M asks for three generators of R/(s) and reconstructions of the original variables, all degree ≤M. At fixed b an unbounded minimum M would disprove P by uncountability and dimension induction for increasing constructible covers. Closures are unsound: for s=x₄+(a x₁+c x₂ᵐ)ᵐ the minimum is m if a≠0, m² if a=0≠c, 1 at the origin. Nor does slice degree bound invariant search: for s=x₀, uⱼ=xⱼ−xⱼ₋₁ᴺ, D=∂/∂s fixing the uⱼ, minimum nonconstant invariant degree is N. On u=0, monomials of degree <N restrict to distinct powers of t. `sharp_invariant_coordinate_search` lacks standalone helpers.

Priorities: exploit uniformity over all finite extensions to test higher-degree restrictions g; use the lift whenever g is a coordinate. For P itself the missing step is an ambient chart theorem for arbitrary D or s. For ¬P one still needs an actual nonpolynomial slice kernel or unbounded certificates at fixed input complexity.