REPORT:

Neither `answer_P` nor `answer_notP` was proved. **The proposed Jacobian descent does work:** given a generic mate for \(F\in\mathbb C[x][y,z]\), it suffices to check that the specialized quotient is a polynomial line at the finitely many roots of the initial Jacobian. What remains unresolved is how to choose a base coordinate \(x\) for an arbitrary \(F\) satisfying `QuotientIsPolynomialRing 3 F`. There is a concrete obstruction to choosing \(x\) by a uniformly bounded-degree search.

**Lean-verified result.** Write \(A=\mathbb C[x]\). `MateGeneric F G` means that for each \(w\in\{y,z\}\) there is a nonzero \(b\in A\) with \(bw\in A[F,G]\). Turn 10's `mate_generic_certificates` obtains such a polynomial \(G\) from a coordinate automorphism over \(\mathbb C(x)\). Turn 18 compiled the following finite-check theorem and its dependencies without `sorry`; turn 11's `mate_coordinate_of_relative` transports the resulting relative automorphism to `IsCoordinate 3`.

```lean
theorem mate_descent_finite (F G : MateR) (hg : MateGeneric F G) (d : ℂ[X]) (hd : d ≠ 0)
    (hJ : mateJac F G = C d)
    (lines : ∀ a : ℂ, d.IsRoot a → QuotientIsPolynomialRing 2 (mateSpec a F)) :
    ∃ e : MateR ≃ₐ[ℂ[X]] MateR, e (X 0) = F := by
  classical
  suffices aux : ∀ n : ℕ, ∀ T : MateR, ∀ b : ℂ[X], b.natDegree = n →
      MateGeneric F T → b ≠ 0 → mateJac F T = C b → b ∣ d →
      ∃ e : MateR ≃ₐ[ℂ[X]] MateR, e (X 0) = F from aux _ G d rfl hg hd hJ dvd_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro T b hn hgen hb hdet hdiv
    by_cases hx : ∃ a : ℂ, b.IsRoot a
    · obtain ⟨a, ha⟩ := hx
      have hda : d.IsRoot a := by
        apply Polynomial.dvd_iff_isRoot.mp
        exact (Polynomial.dvd_iff_isRoot.mpr ha).trans hdiv
      obtain ⟨H, c, hle, hc, he, hfac, hdeg⟩ :=
        mate_repair_at_root F T b hb hdet a ha (lines a hda)
      have hdvd : c ∣ b := hfac ▸ dvd_mul_left _ _
      apply ih c.natDegree (by omega) H c rfl _ hc he (hdvd.trans hdiv)
      intro i
      obtain ⟨v, hv, hi⟩ := hgen i
      exact ⟨v, hv, hle hi⟩
    · exact mate_rootless_aut F T hgen b hdet (fun a ha => hx ⟨a, ha⟩)
```

The proof has three substantive steps:

1. **The Jacobian is a base polynomial.** Write \(by=P(F,G)\), \(cz=Q(F,G)\) with \(b,c\in A\setminus\{0\}\). The chain rule gives \(bc=\operatorname{Jac}(P,Q)(F,G)\operatorname{Jac}(F,G)\). Since degrees in \(y,z\) add in a nonzero product, \(\operatorname{Jac}(F,G)=d(x)\ne0\).
2. **Each repair removes exactly one factor.** At a root \(a\), put \(f=F_a\) and \(D=\operatorname{Jac}(f,-)\). The induced derivation on \(\mathbb C[y,z]/(f)\simeq\mathbb C[t]\) is nonzero: otherwise both partials of \(f\) vanish modulo \(f\), so both ambient partial derivations descend. Their values on \(\bar y,\bar z\) would give the identity matrix, whereas two derivations on \(\mathbb C[t]\), both multiples of \(d/dt\), give a matrix of rank at most one. Hence \(Dr=0\) implies \(r=c+fs\) for a scalar \(c\). Then \(Ds=0\), and if \(s\ne0\) its total degree is strictly smaller than that of \(r\). Induction gives \(\ker D=\mathbb C[f]\). In particular \(G_a=h(F_a)\). Thus \(H=(G-h(F))/(x-a)\) is polynomial, \(A[F,G]\subseteq A[F,H]\), and \(\operatorname{Jac}(F,H)=d/(x-a)\). No new bad root appears.
3. **The remaining denominators cancel.** Once the Jacobian has no roots, substitution by each specialized pair is injective: the chain rule puts both partials of any kernel relation back in the kernel, contradicting minimal degree for a nonzero relation in characteristic zero. If \(P(F,G)=(x-a)r\), specialization and this injectivity give \(P_a=0\) as a polynomial, so \(P\) itself is divisible by \(x-a\). Cancelling all factors in the certificates for \(y,z\) proves surjectivity. The polynomial ring is Noetherian, so the surjective endomorphism is an automorphism. This step uses **injectivity**, not the Jacobian conjecture.

**Why this does not prove \(P\).** Turns 15 and 17 give a verified obstruction. For any proposed degree bound \(B\), put \(m=B+2\) and
\[
F_B=z-(x-z^m)(y-z^{m^2}).
\]
This is a coordinate with polynomial quotient: set \(u=x-z^m,\ v=y-z^{m^2}\); the inverse change is \(z=F_B+uv,\ x=u+z^m,\ y=v+z^{m^2}\). Yet for every polynomial \(s\) of degree at most \(B\) in each variable and every \(c\ne s(0)\), the slice \(F_B=0,\ s=c\) is **not** a polynomial line. Indeed, on a polynomial parametrization with \(\deg z=D>0\), the identity \(z=uv\) forces the degrees of \(z,x,y\) to be \(D,mD,m^2D\). Distinct monomials of \(s-c\) then have distinct degrees by base-\(m\) expansion, so they cannot sum to zero. If \(z\) is a nonzero constant, both \(u,v\) are constant; if \(z=0\), one is zero and the other satisfies a univariate relation with nonzero constant term, so it too is constant. Thus no such parametrization can induce a surjection onto \(\mathbb C[t]\). The nonlinear base coordinate \(u\) works; the example refutes a uniform bound, not \(P\).

There is also a **paper-only** way to obtain the generic mate *if all closed slices for a chosen axis are already known to be lines*. Let \(k\subset\mathbb C\) be generated over \(\mathbb Q\) by the coefficients of \(F\), and choose \(a\in\mathbb C\) transcendental over \(k\). By Abhyankar–Moh–Suzuki, \(f=F_a\) has a complex mate \(H\), normalized to \(\operatorname{Jac}(f,H)=1\). Apply a \(k(a)\)-linear retraction \(\mathbb C\to k(a)\) coefficientwise to \(H\). The resulting \(H_0\) still satisfies \(\operatorname{Jac}(f,H_0)=1\), since that equation is linear in \(H_0\) over \(k(a)\). In the coordinates \(f,H\), this says \(\partial_H(H_0-H)=0\), so \(H_0-H\in\mathbb C[f]\). Hence \(f,H_0\) generate over \(\mathbb C\); projecting the coefficients of their inverse expressions shows they generate over \(k(a)\) as well. Transporting \(a\mapsto x\) gives the generic mate. Turn 19's attempted Lean formalization of linear witness descent did not compile, so this strengthening is not counted as verified.

The fixed-axis descent is therefore complete under its stated hypotheses. The original quotient hypothesis supplies an abstract affine plane, not an ambient base coordinate with polynomial-line slices. No construction of that coordinate, or counterexample to its existence, was established.
