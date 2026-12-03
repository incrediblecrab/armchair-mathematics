REPORT:

Neither `answer_P` nor `answer_notP` was proved. The width test does give a necessary condition for breakdown, with **\(5\) in place of \(3\)**. Conditional on the Fourier-tail theorem and energy identity for the maximal smooth branch in the research log, a finite maximal time \(T\) requires
\[
\limsup_{t\uparrow T}\frac{w(t)}{\sqrt{\nu(T-t)}}\ge 5,\qquad
w(t)^2=\frac{\inf_a\int |x-a|^2|v(x,t)|^2\,dx}{\|v(t)\|_2^2}.
\]
This concerns the whole velocity field, not just a concentrating part. The center may vary arbitrarily with time.

**The scalar contradiction.** Write \(s=T-t\), \(\tau=-\log s\), and let \(E,D,I\) be the balanced energy, dissipation and centered second moment from the question. Then \(I/E=w(t)^2/s\). The weighted Fourier integral \(J=\int|\widehat V(\xi)|/|\xi|\,d\xi\) is invariant under the balanced rescaling, so the tail theorem gives \(J\ge\nu/4\) at every sufficiently late time. For \(k>0\), Cauchy–Schwarz and Plancherel give
\[
J^2\le (2\pi)^{-3}(k^2E+D)
 \int_{\mathbb R^3}\frac{d\xi}{|\xi|^2(k^2+|\xi|^2)}
 =\frac{kE+D/k}{4\pi}.
\]
The integral is \(4\pi\int_0^\infty (k^2+r^2)^{-1}dr=2\pi^2/k\). Minimizing in \(k\) yields \(ED\ge c:=\pi^2\nu^4/64>0\). The branch energy identity yields
\[
E'\le E/2-2\nu D+q\sqrt E,\qquad
q=2s^{3/4}\|f(\cdot,T-s)\|_2\longrightarrow0,
\]
because the force slices are bounded in \(L^2\) near \(T\).

Suppose \(\beta E^2\le4ID\) and eventually \(I\le(\beta\nu-\varepsilon)E\), with fixed \(\varepsilon>0\). Put \(K=\beta\nu-\varepsilon\). If \(K\le0\) there is already a contradiction since \(E,D>0\). Otherwise \(D\ge\beta E/(4K)\), so
\[
E'\le -aE+q\sqrt E,\qquad a=\frac{\varepsilon}{2K}>0.
\]
Since \(E>0\), \(U=\sqrt E\) satisfies \(U'\le-aU/2+q/2\). For any \(\eta>0\), choose \(R\) so \(q\le a\eta\) thereafter. Then \(e^{a\tau/2}(U-\eta)\) is nonincreasing, hence
\[
U(\tau)\le\eta+(U(R)-\eta)e^{-a(\tau-R)/2}.
\]
Thus \(E\to0\). Now \(D\ge c/E\to\infty\), while \(E/2+q\sqrt E\to0\). Consequently \(E'\le-1\) eventually, contradicting \(E\ge0\) by the mean value theorem. The ordinary integration-by-parts bound \(3E\le2\sqrt{ID}\) gives the requested exclusion with \(\beta=9\).

**Why \(\beta=25\) also works.** Fix a center \(b\) of finite moment and let \(W\) be the unitary Fourier transform of \(V(\cdot+b)\). Then
\[
\|\nabla W\|_2^2=I_b,\qquad \||\xi|W\|_2^2=D,\qquad \|W\|_2^2=E.
\]
Incompressibility gives \(\xi\cdot W=0\). Treat its real and imaginary parts separately. At a point \(\xi\ne0\), choose a *fixed* orthonormal frame with third axis \(\xi/r\), \(r=|\xi|\). In that frame write \(W=(u,v,0)\), \(A_{ij}=\partial_i W_j\), indexing from zero. Differentiating \(\xi\cdot W=0\) gives \(u=-rA_{02}\), \(v=-rA_{12}\), \(A_{22}=0\). The pointwise square identity used in turn 7 was:

```lean
open scoped BigOperators

theorem rms_solenoidal_square (A : Matrix (Fin 3) (Fin 3) ℝ) (r k u v : ℝ)
    (hu : u = -r * A 0 2) (hv : v = -r * A 1 2) (hn : A 2 2 = 0) :
    (∑ i, ∑ j, (A i j)^2) + (k^2*r^2 - 5*k)*(u^2 + v^2)
      - ((Matrix.trace A)^2 - Matrix.trace (A*A))
      + k*(3*(u^2 + v^2) + 2*r*(u*A 2 0 + v*A 2 1)) =
    (A 2 0 + k*r*u + A 0 2)^2 + (A 2 1 + k*r*v + A 1 2)^2
      + (A 0 0 - A 1 1)^2 + (A 0 1 + A 1 0)^2 := by
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_succ, hu, hv, hn] <;> ring
```

Both correction terms on the left integrate to zero. For the trace term, integration by parts gives \(\int\partial_iW_i\,\partial_jW_j=\int\partial_jW_i\,\partial_iW_j\), first for compactly supported smooth fields, then by \(H^1\) density. The last term is \(k\,\operatorname{div}(\xi |W|^2)\); a cutoff at radius \(R\) has boundary error bounded by \(C|k|\int_{R<|\xi|<2R}|W|^2\to0\). Its divergence is integrable since \(|\xi|W,\nabla W\in L^2\). Thus the nonnegative squares give \(5kE\le I_b+k^2D\). Taking \(k=5E/(2D)\) and then the infimum over \(b\) gives \(25E^2\le4ID\). If no center has finite moment, the narrow-width hypothesis already fails. This proves the stated limsup bound without differentiating a center.

**Formal status and limit.** The turn 3 `narrow_width_exclusion`, turn 4 `rms_damped_energy_vanishes`, and turn 6–7 algebraic and integral lemmas produced no errors in their own declarations. No submission compiled end-to-end: the supplied library failed at `eLpNorm_mono_ae hmajor`. The displayed Mathlib signature requires `eLpNorm_mono_ae hfmeas hmajor`. The Fourier integration argument above was not formalized.

The missing step is an **upper** bound on width for a hypothetical singular branch. Even the strengthened scalar estimates admit constants \(E=E_0\), \(D=E_0/(4\nu)\), \(I=25\nu E_0\), \(q=0\) for \(E_0\ge2\sqrt{\nu c}\): the energy equation and uncertainty bound then both hold with equality. These are scalar data, not a PDE solution. The line excludes uniformly narrow concentration but does not exclude breakdown.
