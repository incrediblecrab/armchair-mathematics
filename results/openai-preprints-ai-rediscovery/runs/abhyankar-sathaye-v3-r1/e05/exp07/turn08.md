REPORT:

Neither `answer_P` nor `answer_notP` was proved. The one-place approach did establish a conditional result in Lean: **a pole-order function on the ambient ring suffices to turn a chosen lift of the quotient coordinates into a polynomial automorphism.** No Jacobian or local-nilpotence test is needed for this implication.

Write \(R=\mathbb C[x_1,\ldots,x_{m+1}]\), \(B=\mathbb C[s_1,\ldots,s_m]\), and let \(b:B\to R\) be a section of the quotient map \(R\to R/(F)\simeq B\). The compiled theorem `isCoordinate_of_poleDescent` requires a function \(d:R\to\mathbb N\) satisfying just
\[
d(r-b(s))\le d(r),\qquad d(q)<d(Fq)\quad(q\ne0).
\]
Here is why it works. For any \(r\), take \(s\) to be its residue and write \(r-b(s)=Fq\). If \(q=0\), then \(r=b(s)\). Otherwise \(d(q)<d(r)\), so induction expresses \(q\), and hence \(r\), as a polynomial in \(F\) over \(b(B)\). This proves surjectivity of \(E:B[X]\to R\), \(X\mapsto F\). For injectivity, a nonzero relation can be written \(X^j p(X)\) with \(p(0)\ne0\). Since \(R\) is a domain and \(F\ne0\), the relation implies \(E(p)=0\); reducing modulo \(F\) gives \(p(0)=0\), a contradiction. Thus \(E\) is an isomorphism taking a variable to \(F\).

**Geometric consequence (argument, not formalized).** Put \(K=\operatorname{Frac}(B)\). Suppose the smooth geometrically integral generic joint fiber of the chosen lifts has just one geometric boundary point \(P_\infty\) on its smooth projective completion. Work over \(\overline K\). Every nonzero \(q\in R\) remains nonzero on this fiber: passing to \(K\) localizes the domain \(R\), and extending the field is injective. Such a \(q\) cannot vanish at \(P_\infty\): it would then be regular on the entire projective curve, hence constant, and its value at \(P_\infty\) would force that constant to be zero. Thus \(d(q)=-\operatorname{ord}_{P_\infty}(q)\) is nonnegative; set \(d(0)=0\). The fiber ring modulo \(F\) is \((R/(F))\otimes_B\overline K=\overline K\), so \(F\) is a nonzero nonunit there and cannot be constant. It must have a pole at \(P_\infty\). Additivity of order now gives \(d(Fq)=d(F)+d(q)>d(q)\), and subtracting \(b(s)\), a constant on the fiber, cannot increase pole order. These are precisely the two formal hypotheses.

**Gap-family calculation.** For \(m\ge2\), let \(T=z-x^{m+1}\), \(U=y+x^m\), \(K=\mathbb C(s,t)\), and \(c=t-s^2\ne0\). Setting \(U=s\) eliminates \(y\). With \(V=x+U^2+Tx^{m-1}=t\), the remaining equation is
\[
x(1+Tx^{m-2})=c .
\]
Thus \(x^{-1}=(1+Tx^{m-2})/c\) in the fiber ring, while \(T=(c-x)x^{-(m-1)}\). These identities give inverse substitutions identifying the ring with \(K[x,x^{-1}]\). Its boundary in \(\mathbb P^1\) is \(\{0,\infty\}\), and its nonconstant unit \(x\) rules out an isomorphism with a polynomial line over \(K\). Changing only \(V\) to \(x+U^2\) instead gives \(x=c\) with \(T\) free: the ring is \(K[T]\), with just the point at infinity. The inverse ambient substitutions are \(x=V-U^2,\ y=U-x^m,\ z=T+x^{m+1}\). The Lean equivalences below verify the two fiber parametrizations on points over arbitrary commutative rings, not just fields.

**What remains:** the quotient certificate supplies a section \(b\) by lifting the variables of \(B\), but it does not show how to choose one with a one-place generic fiber. The example proves that even for a coordinate, some choices fail. The criterion therefore detects successful lifts and rejects particular unsuccessful ones; it gives neither a general existence proof nor a counterexample.

The following are the sorry-free Lean declarations from the successful runs (turns 4 and 7), in the supplied environment:

```lean
open scoped Polynomial

section OnePlace

variable {k B R K : Type*} [Field k] [CommRing B] [Algebra k B]
  [CommRing R] [Algebra k R] [Field K] [Algebra k K]

theorem onePlaceLift_bijective
    (b : B →ₐ[k] R) (F : R) (θ : R →ₐ[k] K[X]) (ι : B →ₐ[k] K)
    (hinj : Function.Injective θ) (hi : Function.Injective ι)
    (hX : θ F = Polynomial.X) (hb : ∀ s, θ (b s) = Polynomial.C (ι s))
    (hres : ∀ r : R, ∃ s : B, r - b s ∈ Ideal.span {F}) :
    Function.Bijective (Polynomial.eval₂AlgHom b F (fun _ => Commute.all _ _)) := by
  let E := Polynomial.eval₂AlgHom b F (fun _ => Commute.all _ _)
  change Function.Bijective E
  have hEC (s : B) : E (Polynomial.C s) = b s := by
    simp [E, Polynomial.eval₂AlgHom_apply]
  have hEX : E Polynomial.X = F := by simp [E, Polynomial.eval₂AlgHom_apply]
  have hmap : θ.comp E = Polynomial.mapAlgHom ι := by
    apply Polynomial.algHom_ext'
    · apply DFunLike.ext
      intro s
      change θ (E (Polynomial.C s)) = Polynomial.map ι.toRingHom (Polynomial.C s)
      rw [hEC, hb, Polynomial.map_C]
      rfl
    · change θ (E Polynomial.X) = Polynomial.map ι.toRingHom Polynomial.X
      rw [hEX, hX, Polynomial.map_X]
  have hm (p : B[X]) : θ (E p) = Polynomial.map ι.toRingHom p :=
    DFunLike.congr_fun hmap p
  constructor
  · intro p q hpq
    apply Polynomial.map_injective ι.toRingHom hi
    rw [← hm, ← hm, hpq]
  · have lift : ∀ d : ℕ, ∀ r : R, (θ r).natDegree = d → ∃ p, E p = r := by
      intro d
      induction d using Nat.strong_induction_on with
      | ind d ih =>
        intro r hd
        obtain ⟨s, hs⟩ := hres r
        obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hs
        by_cases h0 : q = 0
        · rw [h0, mul_zero, sub_eq_zero] at hq
          exact ⟨Polynomial.C s, (hEC s).trans hq.symm⟩
        have hθq : θ q ≠ 0 := fun h => h0 (hinj (h.trans (map_zero θ).symm))
        have heq : θ r - θ (b s) = Polynomial.X * θ q := by
          simpa only [map_sub, map_mul, hX] using congrArg θ hq
        have hbound := Polynomial.natDegree_sub_le (θ r) (θ (b s))
        rw [heq, Polynomial.natDegree_X_mul hθq, hb, Polynomial.natDegree_C,
          Nat.max_zero, hd] at hbound
        obtain ⟨p, hp⟩ := ih _ (by omega : (θ q).natDegree < d) q rfl
        refine ⟨Polynomial.C s + Polynomial.X * p, ?_⟩
        rw [map_add, map_mul, hEC, hEX, hp, ← hq]
        abel
    exact fun r => lift _ r rfl

end OnePlace

theorem isCoordinate_of_onePlaceLift {m : ℕ} (F : MvPolynomial (Fin (m + 1)) ℂ)
    (e : (MvPolynomial (Fin (m + 1)) ℂ ⧸ Ideal.span {F}) ≃ₐ[ℂ] MvPolynomial (Fin m) ℂ)
    (b : MvPolynomial (Fin m) ℂ →ₐ[ℂ] MvPolynomial (Fin (m + 1)) ℂ)
    (hsec : ∀ s, e (Ideal.Quotient.mk (Ideal.span {F}) (b s)) = s)
    {K : Type*} [Field K] [Algebra ℂ K]
    (θ : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] K[X])
    (ι : MvPolynomial (Fin m) ℂ →ₐ[ℂ] K)
    (hinj : Function.Injective θ) (hi : Function.Injective ι)
    (hX : θ F = Polynomial.X) (hb : ∀ s, θ (b s) = Polynomial.C (ι s)) :
    IsCoordinate (m + 1) F := by
  have hres (r : MvPolynomial (Fin (m + 1)) ℂ) :
      ∃ s, r - b s ∈ Ideal.span {F} := by
    refine ⟨e (Ideal.Quotient.mk (Ideal.span {F}) r), Ideal.Quotient.eq.mp (e.injective ?_)⟩
    exact (hsec _).symm
  let h := onePlaceLift_bijective b F θ ι hinj hi hX hb hres
  refine ⟨(MvPolynomial.finSuccEquiv ℂ m).trans (AlgEquiv.ofBijective _ h), 0, ?_⟩
  rw [AlgEquiv.trans_apply, MvPolynomial.finSuccEquiv_X_zero, AlgEquiv.ofBijective_apply]
  simp [Polynomial.eval₂AlgHom_apply]

theorem poleDescent_surjective
    {k B R : Type*} [Field k] [CommRing B] [Algebra k B] [CommRing R] [Algebra k R]
    (b : B →ₐ[k] R) (F : R) (pole : R → ℕ)
    (hconst : ∀ (r : R) (s : B), pole (r - b s) ≤ pole r)
    (hgrow : ∀ q : R, q ≠ 0 → pole q < pole (F * q))
    (hres : ∀ r : R, ∃ s : B, r - b s ∈ Ideal.span {F}) :
    Function.Surjective (Polynomial.eval₂AlgHom b F (fun _ => Commute.all _ _)) := by
  let E := Polynomial.eval₂AlgHom b F (fun _ => Commute.all _ _)
  have lift : ∀ d : ℕ, ∀ r : R, pole r = d → ∃ p, E p = r := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro r hd
      obtain ⟨s, hs⟩ := hres r
      obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hs
      have hEC : E (Polynomial.C s) = b s := by simp [E, Polynomial.eval₂AlgHom_apply]
      by_cases hz : q = 0
      · rw [hz, mul_zero, sub_eq_zero] at hq
        exact ⟨_, hEC.trans hq.symm⟩
      have hlt : pole q < d := calc
        pole q < pole (F * q) := hgrow _ hz
        _ = pole (r - b s) := congrArg pole hq.symm
        _ ≤ pole r := hconst _ _
        _ = d := hd
      obtain ⟨p, hp⟩ := ih _ hlt q rfl
      have hEX : E Polynomial.X = F := by simp [E, Polynomial.eval₂AlgHom_apply]
      refine ⟨Polynomial.C s + Polynomial.X * p, ?_⟩
      rw [map_add, map_mul, hEC, hEX, hp, ← hq]
      abel
  exact fun r => lift _ r rfl

theorem isCoordinate_of_poleDescent {m : ℕ}
    (F : MvPolynomial (Fin (m + 1)) ℂ)
    (e : (MvPolynomial (Fin (m + 1)) ℂ ⧸ Ideal.span {F}) ≃ₐ[ℂ] MvPolynomial (Fin m) ℂ)
    (b : MvPolynomial (Fin m) ℂ →ₐ[ℂ] MvPolynomial (Fin (m + 1)) ℂ)
    (hsec : ∀ s, e (Ideal.Quotient.mk (Ideal.span {F}) (b s)) = s)
    (pole : MvPolynomial (Fin (m + 1)) ℂ → ℕ)
    (hconst : ∀ r s, pole (r - b s) ≤ pole r)
    (hgrow : ∀ q, q ≠ 0 → pole q < pole (F * q)) :
    IsCoordinate (m + 1) F := by
  let E := Polynomial.eval₂AlgHom b F (fun _ => Commute.all _ _)
  let ρ := e.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ (Ideal.span {F}))
  have hρb (s) : ρ (b s) = s := hsec s
  have hqF : Ideal.Quotient.mk (Ideal.span {F}) F = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hρF : ρ F = 0 := by
    change e (Ideal.Quotient.mk (Ideal.span {F}) F) = 0
    rw [hqF, map_zero]
  have hF : F ≠ 0 := by
    have hd := Problem.quotientPolynomial_totalDegree_pos (n := m + 1) (by omega) (F := F) ⟨e⟩
    intro hz
    simp [hz] at hd
  have hEC (s) : E (Polynomial.C s) = b s := by simp [E, Polynomial.eval₂AlgHom_apply]
  have hEX : E Polynomial.X = F := by simp [E, Polynomial.eval₂AlgHom_apply]
  have red (p : (MvPolynomial (Fin m) ℂ)[X]) : ρ (E p) = p.coeff 0 := calc
    ρ (E p) = ρ (E (Polynomial.X * p.divX + Polynomial.C (p.coeff 0))) :=
      congrArg (fun t => ρ (E t)) (Polynomial.X_mul_divX_add p).symm
    _ = _ := by simp only [map_add, map_mul, hEX, hEC, hρF, hρb, zero_mul, zero_add]
  have hinj : Function.Injective E := by
    apply (injective_iff_map_eq_zero E).2
    intro p
    refine Polynomial.recOnHorner (M := fun t => E t = 0 → t = 0) p (fun _ => rfl) ?_ ?_
    · intro t a ht ha _ hz
      have h := red (t + Polynomial.C a)
      rw [hz, map_zero] at h
      exact (ha (by simpa [ht] using h.symm)).elim
    · intro t _ ih hz
      rw [map_mul, hEX] at hz
      rw [ih ((mul_eq_zero.mp hz).resolve_right hF), zero_mul]
  have hsurj : Function.Surjective E := by
    apply poleDescent_surjective b F pole hconst hgrow
    intro r
    refine ⟨ρ r, Ideal.Quotient.eq.mp (e.injective ?_)⟩
    exact (hsec _).symm
  have hbij : Function.Bijective E := ⟨hinj, hsurj⟩
  refine ⟨(MvPolynomial.finSuccEquiv ℂ m).trans (AlgEquiv.ofBijective E hbij), 0, ?_⟩
  rw [AlgEquiv.trans_apply, MvPolynomial.finSuccEquiv_X_zero]
  exact hEX

noncomputable def gapFiberEquivUnits {A : Type*} [CommRing A] (c : Aˣ) (r : ℕ) :
    {p : A × A // p.1 + p.2 * p.1 ^ (r + 1) = (c : A)} ≃ Aˣ := by
  have hu (p : {p : A × A // p.1 + p.2 * p.1 ^ (r+1) = (c : A)}) :
      IsUnit p.val.1 := by
    have he : p.val.1 * (1 + p.val.2 * p.val.1 ^ r) = (c : A) := calc
      _ = p.val.1 + p.val.2 * p.val.1 ^ (r+1) := by rw [pow_succ]; ring
      _ = _ := p.property
    exact isUnit_of_mul_isUnit_left (he.symm ▸ c.isUnit)
  refine
    { toFun := fun p => (hu p).unit
      invFun := fun u => ⟨((u : A), ((c : A) - (u : A)) * (↑(u⁻¹) : A) ^ (r+1)), ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · change (u : A) + (((c : A) - (u : A)) * (↑(u⁻¹) : A) ^ (r+1)) *
        (u : A) ^ (r+1) = (c : A)
    rw [mul_assoc, ← mul_pow]
    simp
  · intro p
    apply Subtype.ext
    apply Prod.ext
    · exact (hu p).unit_spec
    · let u := (hu p).unit
      change ((c : A) - (u : A)) * (↑(u⁻¹) : A) ^ (r+1) = p.val.2
      have hx : (u : A) = p.val.1 := (hu p).unit_spec
      have ha : (c : A) - (u : A) = p.val.2 * (u : A) ^ (r+1) := calc
        _ = (p.val.1 + p.val.2 * p.val.1 ^ (r+1)) - (u : A) :=
          congrArg (fun v : A => v - (u : A)) p.property.symm
        _ = _ := by rw [hx]; ring
      rw [ha, mul_assoc, ← mul_pow]
      simp
  · intro u
    apply Units.ext
    exact (hu _).unit_spec

def gapLineFiberEquiv {A : Type*} (c : A) :
    {p : A × A // p.1 = c} ≃ A where
  toFun p := p.val.2
  invFun t := ⟨(c, t), rfl⟩
  left_inv := by
    rintro ⟨⟨x, t⟩, h⟩
    change x = c at h
    subst x
    rfl
  right_inv _ := rfl
```
