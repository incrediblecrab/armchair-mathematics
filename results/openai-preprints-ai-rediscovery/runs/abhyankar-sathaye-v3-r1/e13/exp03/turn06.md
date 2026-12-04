REPORT:

Neither `answer_P` nor `answer_notP` was proved. Turn 5 compiled without `sorry` and established the **odd-degree double-cover obstruction**. It certifies that \(y^2+x+x^3z^2\) is not a coordinate despite having no critical points. A second application of the same obstruction shows why this control cannot be a counterexample to \(P\): its zero-fiber ring is not factorial.

The main compiled lemma was:

```lean
theorem not_coordinate_of_split_prime {n : ℕ} (F h g : MvPolynomial (Fin n) ℂ)
    (ho : Odd F.totalDegree) (hs : h.totalDegree < F.totalDegree) (hp : Prime h)
    (hd : h ∣ F - g^2) : ¬ IsCoordinate n F := by
  intro hc
  obtain ⟨e⟩ := polynomial_cover_of_coordinate hc
  have hi : Irreducible (e (base F h)) :=
    (MulEquiv.irreducible_iff e).mpr (base_irreducible F h ho hs hp)
  exact base_not_prime_of_square hp.not_isUnit hd ((MulEquiv.prime_iff e).mp hi.prime)
```

The full Lean text, including the supporting lemmas and `smooth_control_noncoordinate`, is in turn 5 (`exit 0`). The proof works in \(S=R[W]/(W^2-F)\), with \(N(a+bW)=a^2-Fb^2\). If \(b\ne0\), the norm has degree at least \(\deg F\): the two terms cannot cancel at the top because their degrees have opposite parity. Thus if \(N(u)\mid h\), then \(u=a\) and \(a^2\mid h\), forcing \(a\) to be a unit. Now a factorization \(h=uv\) in \(S\) gives \(h^2=N(u)N(v)\) in \(R\). Primality of \(h\) puts it in one norm as a factor; cancelling shows the other norm divides \(h\), hence is a unit. Its element is then a unit as well, by conjugation. Since \(h\) itself is not a unit in \(S\) (compare constant coefficients in an inverse), it is irreducible there. But \(h\mid(W-g)(W+g)\) and \(h\) divides neither factor: both have \(W\)-coefficient \(1\). This contradicts factoriality of \(S\), which would hold if \(F\) were a coordinate, since replacing the generator \(F\) by \(W\) would give polynomial generators for \(S\).

**Control.** For \(F=y^2+x+x^3z^2\), take \(h=x,\ g=y\). Then \(\deg F=5\) and \(F-g^2=x(1+x^2z^2)\). The compiled `smooth_control_gradient` uses the identity
\[
(1-3x^2z^2)F_x+\tfrac92xz^3F_z=1.
\]
There is also a paper deduction about the quotient, not a separately compiled Lean theorem: write its ring as \(\mathbb C[x,z][y]/(y^2-D)\), where \(D=-x-x^3z^2\). Here \(\deg D=5\) and \(x\mid D-0^2\). Applying the same irreducibility and nonprimality arguments with \(W=y,\ h=x,\ g=0\) shows that \(x\) is irreducible but not prime **in the zero-fiber ring itself**. That ring therefore cannot be \(\mathbb C^{[2]}\).

**Split-parametrization test (exact, on paper).** For any \(H\in\mathbb C[x,y]\), take
\[
(s,t)\longmapsto (s^2,t,s+H(s^2,t)).
\]
Its implicit equation is \(F_H=(z-H(x,y))^2-x\): the inverse on this hypersurface is \((s,t)=(z-H(x,y),y)\), and substitution recovers \(x\) precisely by the displayed equation. Thus the quotient is independently certified polynomial. Although \(F_H\bmod x=(z-H(0,y))^2\), the putatively impossible norm is explicit:
\[
N\bigl(z-H(x,y)+W\bigr)=(z-H(x,y))^2-F_H=x.
\]
This test exhibits the distinction the search needs: a square restriction makes \(x\) nonprime in the cover, but does not make it irreducible. The supplied square-component argument rules out the odd-degree certificate more generally for \(h=x\) in these polynomial quotients. The obstruction is therefore useful for certifying noncoordinates, but no independently certified polynomial quotient triggering it was found.
