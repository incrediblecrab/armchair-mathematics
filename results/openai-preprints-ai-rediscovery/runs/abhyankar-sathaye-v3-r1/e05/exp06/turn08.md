REPORT:

Neither `answer_P` nor `answer_notP` is proved. **An invertible repaired pencil is sufficient in every dimension. For prescribed lifts, such a repair exists exactly when those lifts already complete \(F\).** In particular, some endpoints admit no repair even when \(F=x\) is a coordinate. The general missing step is choosing the lifts, not verifying an inverse once the pencil is found.

**The checked criterion.** Write \(R=\mathbb C[X_1,\ldots,X_n]\), \(B=R/(F)\), and let \(u\) be an extra variable. Suppose \(B\) is a polynomial ring and \(\sigma\) is a \(\mathbb C\)-algebra automorphism of \(R[u]\) fixing \(u\). It suffices that \(\sigma(F)|_{u=0}=F\) and \(\sigma(F)|_{u=F}=0\); no group law for the pencil is needed. Indeed, \(F\) is irreducible by the verified zero-fiber result. It remains irreducible as a constant polynomial in \(R[u]\), since degrees in \(u\) add in a factorization. Thus \(\sigma(F)\) is irreducible. The graph identity gives \(u-F\mid\sigma(F)\), so the cofactor is a unit, necessarily constant in \(u\). Evaluation at zero and cancellation of \(F\ne0\) show that the cofactor is \(-1\). Hence \(\sigma(F)=F-u\).

Now reduction \(R[u]\to B[u]\) has kernel \((F)\), as does \(p\mapsto(\sigma p)|_{u=F}\), since \(\sigma(F)=F-u\). Both maps are surjective. Consequently \(R\cong B[u]\), and the isomorphism \(R\to B[u]\) sends \(F\) to \(u\): explicitly it sends \(r\) to the reduction of \(\sigma^{-1}(r)\), and \(\sigma^{-1}(F)=F+u\). Identifying \(B\) with the given polynomial ring gives `IsCoordinate`.

**What the endpoints require.** Let \(a(s)\) parametrize \(F=0\), with \(b(a(s))=s\), and prescribe \(T_{F(x)}(x)=a(b(x))\). For an invertible repair, the completion and its polynomial inverse are
\[
H(x)=(F(x),b(x)),\qquad H^{-1}(u,s)=T_u^{-1}(a(s)).
\]
The graph identity gives \(H^{-1}H=\mathrm{id}\). Conversely, for \(x=T_u^{-1}(a(s))\), translation gives \(F(x)-u=F(a(s))=0\); hence \(a(b(x))=T_u(x)=a(s)\), and injectivity of \(a\) gives \(b(x)=s\). This proves \(HH^{-1}=\mathrm{id}\). In the other direction, if \(H\) is a polynomial automorphism, then \(T_u(x)=H^{-1}(F(x)-u,b(x))\) is the required repair, with inverse \(T_{-u}\). Its difference from straight interpolation really is \(u(u-F)K\): each component of the difference is \(uE\) by the zero endpoint, and the graph endpoint gives \(F E(F)=0\). Since \(F\ne0\) in the domain \(R\), \(u-F\) divides \(E\).

This equivalence rules out a universal repair **with lifts held fixed**. Take \(F=x\), \(a(s,t)=(0,s,t)\), and \(b(x,y,z)=((1+x)y,z)\). These are valid quotient data. But \(T_{-1}\) would have to send both \((-1,0,0)\) and \((-1,1,0)\) to \((0,0,0)\). No choice of \(K\) can even make that specialization injective. This is not a counterexample to \(P\): changing the lifts to \((y,z)\) removes the obstruction.

**The proposed example and quadratic test.** For \(f=x+y^2\), the chart \((x,y,z)\mapsto(f,b,z)\), \(b=y+f^2\), has inverse \((f,b,z)\mapsto(f-(b-f^2)^2,b-f^2,z)\). Translating \(f\mapsto f-u\) in this chart gives exactly \(Y=y+2uf-u^2\) and \(T_u=(f-u-Y^2,Y,z)\). Thus \(T_{-u}\) is an actual polynomial inverse over \(\mathbb C[u]\). By contrast, the straight pencil gives \(f(T_u)=(f-u)(1-uf^2)\); its nonunit cofactor precludes invertibility.

For a separate candidate quadratic in \(X\), the checked identity is
\[
T_u(x)-T_u(y)=J_XT_u\bigl((x+y)/2\bigr)(x-y).
\]
It follows termwise from \(x_jx_k-y_jy_k=(x_j-y_j)m_k+m_j(x_k-y_k)\), where \(m=(x+y)/2\). A nowhere-zero determinant therefore makes every \(T_u\) injective and makes \((u,x)\mapsto(u,T_u(x))\) injective. When the coefficients are polynomial in \(u\), the characteristic-zero Ax–Grothendieck theorem in its polynomial-inverse form gives a polynomial inverse to the total map, which necessarily preserves \(u\). **The Lean check covers the midpoint identity and total injectivity, not the invocation of Ax–Grothendieck.** This is a test of a proposed repair, not an existence proof.

**Lean record.** Turns 5 and 7 independently compiled with exit code 0 and no `sorry`. Turn 7 contains the exact checked text for `repairedEquiv`, `straight_and_repair_delta`, `graphCompletion`, `prescribed_endpoint_no_injective_pencil`, `quad_midpoint_difference`, `quad_injective_of_det`, and `quad_total_injective`. The reusable implication to the formal `IsCoordinate`, including its dependencies, is the following Turn 5 text:

```lean
open MvPolynomial

section PencilDescent

variable {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]

abbrev pencilIdeal (F : R) : Ideal R := Ideal.span {F}

noncomputable abbrev pencilReduce (F : R) :
    Polynomial R →ₐ[k] Polynomial (R ⧸ pencilIdeal F) :=
  Polynomial.mapAlgHom (Ideal.Quotient.mkₐ k (pencilIdeal F))

theorem pencil_reduce_zero (F : R) (p : Polynomial R) :
    pencilReduce (k := k) F p = 0 ↔ Polynomial.C F ∣ p := by
  change Polynomial.map (Ideal.Quotient.mk (pencilIdeal F)) p = 0 ↔ _
  rw [Polynomial.ext_iff, Polynomial.C_dvd_iff_dvd_coeff]
  simp only [Polynomial.coeff_map, Polynomial.coeff_zero, Ideal.Quotient.eq_zero_iff_mem,
    pencilIdeal, Ideal.mem_span_singleton]

theorem pencil_reduce_eq_eval {F : R} (σ : Polynomial R ≃ₐ[k] Polynomial R)
    (ht : σ (Polynomial.C F) = Polynomial.C F - Polynomial.X) (p q : Polynomial R) :
    pencilReduce (k := k) F p = pencilReduce (k := k) F q ↔
      Polynomial.eval F (σ p) = Polynomial.eval F (σ q) := by
  have hz (s : Polynomial R) :
      pencilReduce (k := k) F s = 0 ↔ Polynomial.eval F (σ s) = 0 := by
    rw [pencil_reduce_zero]
    change _ ↔ (σ s).IsRoot F
    rw [← Polynomial.dvd_iff_isRoot]
    have hs : Polynomial.X - Polynomial.C F = -(σ (Polynomial.C F)) := by rw [ht]; abel
    rw [hs, neg_dvd]
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨σ a, map_mul σ _ _⟩
    · rintro ⟨a, ha⟩
      refine ⟨σ.symm a, σ.injective ?_⟩
      rwa [map_mul, AlgEquiv.apply_symm_apply]
  simpa only [map_sub, Polynomial.eval_sub, sub_eq_zero] using hz (p - q)

noncomputable def pencilForward (F : R) (σ : Polynomial R ≃ₐ[k] Polynomial R) :
    R →ₐ[k] Polynomial (R ⧸ pencilIdeal F) :=
  ((pencilReduce (k := k) F).comp σ.symm.toAlgHom).comp Polynomial.CAlgHom

theorem pencilForward_bijective {F : R} (σ : Polynomial R ≃ₐ[k] Polynomial R)
    (ht : σ (Polynomial.C F) = Polynomial.C F - Polynomial.X) :
    Function.Bijective (pencilForward F σ) := by
  constructor
  · intro x y h
    change pencilReduce (k := k) F (σ.symm (Polynomial.C x)) =
      pencilReduce (k := k) F (σ.symm (Polynomial.C y)) at h
    simpa only [AlgEquiv.apply_symm_apply, Polynomial.eval_C] using
      (pencil_reduce_eq_eval σ ht _ _).mp h
  · intro y
    obtain ⟨p, hp⟩ := Polynomial.map_surjective (Ideal.Quotient.mk (pencilIdeal F))
      Ideal.Quotient.mk_surjective y
    refine ⟨Polynomial.eval F (σ p), ?_⟩
    rw [← hp]
    change pencilReduce (k := k) F (σ.symm (Polynomial.C _)) = pencilReduce (k := k) F p
    apply (pencil_reduce_eq_eval σ ht _ _).mpr
    rw [AlgEquiv.apply_symm_apply, Polynomial.eval_C]

theorem pencilForward_F {F : R} (σ : Polynomial R ≃ₐ[k] Polynomial R)
    (ht : σ (Polynomial.C F) = Polynomial.C F - Polynomial.X)
    (hx : σ Polynomial.X = Polynomial.X) :
    pencilForward F σ F = Polynomial.X := by
  have h : pencilReduce (k := k) F Polynomial.X = Polynomial.X := Polynomial.map_X _
  rw [← h]
  apply (pencil_reduce_eq_eval σ ht (σ.symm (Polynomial.C F)) _).mpr
  rw [AlgEquiv.apply_symm_apply, hx, Polynomial.eval_C, Polynomial.eval_X]

theorem pencilForward_endpoint {F : R} (σ : Polynomial R ≃ₐ[k] Polynomial R)
    (ht : σ (Polynomial.C F) = Polynomial.C F - Polynomial.X) (b : R) :
    pencilForward F σ (Polynomial.eval F (σ (Polynomial.C b))) =
      Polynomial.C (Ideal.Quotient.mk (pencilIdeal F) b) := by
  have h : pencilReduce (k := k) F (Polynomial.C b) =
      Polynomial.C (Ideal.Quotient.mk (pencilIdeal F) b) := Polynomial.map_C _
  rw [← h]
  apply (pencil_reduce_eq_eval σ ht (σ.symm (Polynomial.C _)) _).mpr
  rw [AlgEquiv.apply_symm_apply, Polynomial.eval_C]

theorem pencil_fixed_multiple_zero {F b : R} (σ : Polynomial R ≃ₐ[k] Polynomial R)
    (ht : σ (Polynomial.C F) = Polynomial.C F - Polynomial.X)
    (hx : σ Polynomial.X = Polynomial.X)
    (hb : Polynomial.eval F (σ (Polynomial.C b)) = b) (hd : F + 1 ∣ b) : b = 0 := by
  have h := pencilForward_endpoint σ ht b
  rw [hb] at h
  obtain ⟨t, ht'⟩ := hd
  have hz : Ideal.Quotient.mk (pencilIdeal F) b = 0 := calc
    _ = Polynomial.eval (-1) (pencilForward F σ b) := by rw [h, Polynomial.eval_C]
    _ = 0 := by rw [ht', map_mul, map_add, pencilForward_F σ ht hx, map_one,
                  Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
                  Polynomial.eval_one, neg_add_cancel, zero_mul]
  apply (pencilForward_bijective σ ht).1
  rw [h, hz, map_zero, map_zero]

end PencilDescent

theorem pencil_irred_const {R : Type*} [CommRing R] [IsDomain R]
    {F : R} (hF : Irreducible F) : Irreducible (Polynomial.C F) := by
  refine irreducible_iff.mpr ⟨?_, ?_⟩
  · intro hu
    exact hF.not_isUnit (by simpa using hu.map (Polynomial.evalRingHom (0 : R)))
  · intro p q hpq
    have hn : Polynomial.C F ≠ 0 := by simpa using hF.ne_zero
    have hp : p ≠ 0 := fun h => hn (by rw [hpq, h, zero_mul])
    have hq : q ≠ 0 := fun h => hn (by rw [hpq, h, mul_zero])
    have hd := congrArg Polynomial.natDegree hpq
    rw [Polynomial.natDegree_C, Polynomial.natDegree_mul hp hq] at hd
    have ep := Polynomial.eq_C_of_natDegree_eq_zero (p := p) (by omega)
    have eq := Polynomial.eq_C_of_natDegree_eq_zero (p := q) (by omega)
    rw [ep, eq, ← map_mul] at hpq
    rcases hF.isUnit_or_isUnit (Polynomial.C_injective hpq) with h | h
    · exact Or.inl (ep ▸ h.map Polynomial.C)
    · exact Or.inr (eq ▸ h.map Polynomial.C)

theorem pencil_graph_forces_translation {R : Type*} [CommRing R] [IsDomain R]
    {F : R} (hF : Irreducible F) (σ : Polynomial R ≃+* Polynomial R)
    (hzero : Polynomial.eval 0 (σ (Polynomial.C F)) = F)
    (hgraph : Polynomial.eval F (σ (Polynomial.C F)) = 0) :
    σ (Polynomial.C F) = Polynomial.C F - Polynomial.X := by
  have hi := (MulEquiv.irreducible_iff σ).mpr (pencil_irred_const hF)
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hgraph
  have hu := (hi.isUnit_or_isUnit hq).resolve_left (Polynomial.not_isUnit_X_sub_C F)
  obtain ⟨a, _, rfl⟩ := Polynomial.isUnit_iff.mp hu
  have he := congrArg (Polynomial.eval 0) hq
  simp only [hzero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, zero_sub] at he
  have hc : F * (1 + a) = 0 := by linear_combination he
  have ha : a = -1 := by
    have h := (mul_eq_zero.mp hc).resolve_left hF.ne_zero
    linear_combination h
  rw [hq, ha, map_neg, map_one]
  ring

theorem isCoordinate_of_repaired_pencil {n : ℕ} {F : MvPolynomial (Fin (n+1)) ℂ}
    (hF : QuotientIsPolynomialRing (n+1) F)
    (σ : Polynomial (MvPolynomial (Fin (n+1)) ℂ) ≃ₐ[ℂ]
         Polynomial (MvPolynomial (Fin (n+1)) ℂ))
    (hx : σ Polynomial.X = Polynomial.X)
    (hzero : Polynomial.eval 0 (σ (Polynomial.C F)) = F)
    (hgraph : Polynomial.eval F (σ (Polynomial.C F)) = 0) : IsCoordinate (n+1) F := by
  have hir : Irreducible F := by
    simpa using Problem.allFibers_irreducible (by omega) hF 0
  have ht := pencil_graph_forces_translation hir σ.toRingEquiv hzero hgraph
  obtain ⟨e⟩ := hF
  let d := AlgEquiv.ofBijective (pencilForward F σ) (pencilForward_bijective σ ht)
  let m := Polynomial.mapAlgEquiv e.symm
  refine ⟨((finSuccEquiv ℂ n).trans m).trans d.symm, 0, ?_⟩
  change d.symm (m ((finSuccEquiv ℂ n) (X 0))) = F
  apply d.symm_apply_eq.mpr
  rw [finSuccEquiv_X_zero]
  change Polynomial.map e.symm.toAlgHom.toRingHom Polynomial.X = pencilForward F σ F
  rw [Polynomial.map_X, pencilForward_F σ ht hx]
```
