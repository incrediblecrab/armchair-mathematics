REPORT: Neither `Problem.answer_P` nor `Problem.answer_notP` is proved. Lean checked the compact-test identity and estimate without any pressure-decay assumption. Analytically, comparison with a preterminal strong solution reduces to the sign of a specific energy flux at infinity. I did not establish that sign.

**Verified Lean result.** For every `EulerGlobalSol`, every smooth compactly supported solenoidal \(\phi\), and \(0\le a\le b\), `EnergyFlux.compact_test_identity` gives
\[
\langle v(b)-v(a),\phi\rangle
=\int_a^b\!\int_{\mathbb R^3}v\cdot D\phi[v].
\]
The pressure cancels **before** any limit: the difference \(v\cdot D\phi[v]-\partial_t v\cdot\phi\) is the divergence of \((v\cdot\phi)v+p\phi\), a compactly supported field even if \(p\) grows at infinity. The argument includes \(a=0\).

The exact Lean source for the verified results and their helpers is the turn-5 block from `open MeasureTheory Set` through the end of `compact_test_bound`, stopping immediately before `theorem slice_energy` and closing with `end EnergyFlux`. The concluding proof was:

```lean
theorem compact_test_bound {u₀ φ : X → X} {v : X → ℝ → X} {p : X → ℝ → ℝ}
    (hs : EulerGlobalSol u₀ v p) (hφ : ContDiff ℝ ∞ φ) (kφ : HasCompactSupport φ)
    (dφ : ∀ x, divR φ x = 0) {E K a b : ℝ}
    (hE : ∀ t ≥ 0, (∫ x : X, ‖v x t‖ ^ 2) ≤ E) (hK : ∀ x, ‖fderiv ℝ φ x‖ ≤ K)
    (ha : 0 ≤ a) (hab : a ≤ b) :
    |(∫ x, Inner.inner ℝ (v x b) (φ x)) - (∫ x, Inner.inner ℝ (v x a) (φ x))| ≤
      E * (b-a) * K := by
  rw [compact_test_identity hs hφ kφ dφ ha hab, ← Real.norm_eq_abs]
  have hk := (norm_nonneg _).trans (hK 0)
  have he := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun t => ∫ x, Inner.inner ℝ (v x t) (fderiv ℝ φ x (v x t)))
    (a := a) (b := b) (C := K * E) (by
      intro t ht
      rw [uIoc_of_le hab] at ht
      have ht' := ha.trans ht.1.le
      rw [Real.norm_eq_abs]
      exact (stress_bound (hs.square_integrable t ht') hK).trans
        (mul_le_mul_of_nonneg_left (hE t ht') hk))
  rw [abs_of_nonneg (sub_nonneg.mpr hab)] at he
  linarith only [he]
```

**Extension to a strong branch, analytically.** Fix a preterminal interval \([0,T]\) and a strong Euler solution \(U\in C([0,T];H^s)\cap C^1([0,T];L^2)\), \(s>5/2\), with the same datum. To test against \(U\) without introducing the pressure of \(v\), use a uniform time mesh of width \(h\). At each node approximate \(U\) within \(h^2\) in \(H^s\) by a compact smooth solenoidal field, then interpolate linearly in time to obtain \(\Phi_h\).

The solenoidal approximation can be made explicitly: truncate the Fourier transform to \(1/N\le|\xi|\le N\), obtaining \(U_N\to U\) in \(H^s\) at the node. Its vector potential with transform \(i\xi\times\widehat U_N/|\xi|^2\) belongs to every \(H^m\). Cutting off that potential in space converges in integer \(H^m\), \(m>s+1\), by the product rule and square-integrable derivative tails. Taking the curl therefore approximates \(U_N\) in \(H^s\) while preserving zero divergence exactly.

Uniform continuity of \(U\) in \(H^s\) now gives \(\Phi_h\to U\) uniformly in \(H^s\), hence uniformly in \(L^2\) and in gradient supremum norm. On each open mesh interval, the \(L^2\) error of the interpolated slope is at most \(2h+\omega_{\partial_tU}(h)\), where \(\omega_{\partial_tU}\) is the \(L^2\) modulus of continuity. Each fixed compact-test pairing is absolutely continuous by the verified identity and estimate, so the product rule permits the piecewise affine time coefficients. Passing to the limit costs at most \(\sqrt E\) times each endpoint \(L^2\) error, \(\sqrt E\|\partial_t(\Phi_h-U)\|_{L^1_tL^2_x}\) for the time derivative, and \(E\|D(\Phi_h-U)\|_{L^1_tL^\infty_x}\) for the stress. Thus
\[
\langle v(t),U(t)\rangle-\|u_0\|_2^2
=\int_0^t\!\int \bigl(v\cdot\partial_tU+v\cdot DU[v]\bigr).
\]

Put \(w=v-U\). The strong equation gives \(\nabla p_U=-\partial_tU-DU[U]\in L^2\). Its pairing with \(v\) vanishes: in Fourier space a curl-free \(L^2\) field is parallel to \(\xi\), whereas a solenoidal \(L^2\) field is perpendicular to \(\xi\). Likewise \(\int U\cdot DU[w]=\int w\cdot\nabla(|U|^2/2)=0\). The cross-pairing change is therefore \(\int_0^t\int w\cdot DU[w]\). The same two cancellations with \(U\) give conservation of its strong energy. Expanding the squared distance yields the requested sign:
\[
\boxed{\ \|w(t)\|_2^2=D(t)-2\int_0^t\!\int w\cdot DU[w],\qquad
D(t)=\|v(t)\|_2^2-\|u_0\|_2^2.\ }
\]

**Flux and remaining obstruction.** Let \(0\le\chi\le1\) be smooth, compactly supported, and equal to one near zero, and set \(\chi_R(x)=\chi(x/R)\). Dotting the classical equation with \(2v\) gives \(\partial_t|v|^2=-\operatorname{div}((|v|^2+2p)v)\). Multiply by \(\chi_R\), integrate by parts on its compact support, and integrate in time. Dominated convergence applies to the two **endpoint energies**, since both are integrable. Consequently
\[
D(t)=\lim_{R\to\infty}\int_0^t\!\int
 (|v|^2+2p)\,v\cdot\nabla\chi_R .
\]
This proves existence of the combined flux limit analytically, without taking separate limits of its kinetic and pressure terms. The Lean proof of the cutoff balance was **not** verified: `slice_energy` stopped at a `div_add_at` rewrite for `B + (C + C)`, so the dependent `cutoff_energy_balance` cannot be counted as checked.

If this limit is nonpositive at **every** preterminal time, then \(y(t)=\|w(t)\|_2^2\) satisfies \(y(t)\le 2\int_0^t\|DU(s)\|_\infty y(s)\,ds\). Grönwall gives \(v=U\), and in fact \(D=0\). The formal ceiling \(E\) does not give that sign: it bounds the quadratic energy, not the cubic transport or the pressure work in the expanding annuli. This line gives a comparison criterion, not a proof that every `EulerGlobalSol` satisfies it.
