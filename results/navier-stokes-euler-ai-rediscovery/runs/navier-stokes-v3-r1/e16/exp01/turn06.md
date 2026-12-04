REPORT:

**Neither `answer_P` nor `answer_notP` is proved.** For the specified Gaussian trial, the defect test passes on the **entire half-line**, for arbitrary amplitude \(A\). One explicit threshold, with no unspecified operator constant, is
\[
\begin{gathered}
G=(12\pi^2/125)^{1/5},\qquad K=7200\,\nu^{-4/5},\qquad D=G(30\nu)^{-1/5},\\
N=\max\!\left(1,\left\lceil(8K|A|G)^5/5\right\rceil\right),\qquad
\boxed{\epsilon_0=(8KD\,2^N)^{-1}}.
\end{gathered}
\]
The finite-slab fixed-point argument was checked at the Lean declaration level. The application to Navier–Stokes, including the explicit value of \(K\), is analytic, not Lean-verified.

**Gaussian defect and slab tests.** Write \(g(x)=2(-x_2,x_1,0)e^{-|x|^2}\). In cylindrical coordinates,
\[
\|g\|_5^5
=64\pi\int_0^\infty \rho^6e^{-5\rho^2}\,d\rho
       \int_{\mathbb R}e^{-5z^2}\,dz
=\frac{12\pi^2}{125}.
\]
The initial velocity is divergence-free. Every derivative of the manufactured force is a sum of polynomials times spatial Gaussians and decaying time exponentials, so it satisfies the prescribed decay at every order.

At \(\epsilon=0\), \(w\) solves the equation with zero pressure by the definition of the force. Since the Leray projection fixes \(g\), the mild defect at general \(\epsilon\) is exactly
\[
d(t)=\epsilon\int_0^t e^{-s}e^{\nu(t-s)\Delta}g\,ds.
\]
With \(q=1+4\nu t\), differentiating the heat evolution of the scalar Gaussian gives \(e^{\nu t\Delta}g(x)=q^{-2}g(x/\sqrt q)\). Its spatial \(L^5\) norm is therefore \(Gq^{-17/10}\). Since \(\int_0^\infty q^{-17/2}\,dt=(30\nu)^{-1}\), Minkowski applied to the time translates of this heat evolution, extended by zero to negative times, gives \(\|d\|_{L^5_{t,x}}\le|\epsilon|D=:\delta\).

Set \(t_i=-\log(1-i/N)/5\) for \(0\le i<N\), and \(t_N=\infty\). On **each** slab, including the last, \(\int_{t_i}^{t_{i+1}}e^{-5t}\,dt=1/(5N)\). Hence \(W_i=|A|G(5N)^{-1/5}\) satisfies \(KW_i\le1/8\). Take \(R_i=\delta\,2^{i+1}\). If \(|\epsilon|\le\epsilon_0\), then \(KR_i\le1/8\), and consequently
\[
K(2W_iR_i+R_i^2)\le 3R_i/8\le R_i/2,\qquad
2K(W_i+R_i)\le 1/2.
\]
The full history, not just the current slab, fits in the ball: \(\delta+\sum_{i=0}^jR_i/2=R_j\). With the previous slabs fixed, the current error map is thus a contraction of its closed ball into itself. This produces a mild solution of finite spacetime \(L^5\) norm because there are only finitely many slabs. For these smooth data, the usual local mild uniqueness and Serrin continuation criterion then preclude finite-time breakdown of the classical branch.

**Justification of the explicit bilinear constant.** Let \(h_s\) be the three-dimensional heat kernel at heat time \(s\). Each component kernel of \(e^{s\Delta}\mathbb P\operatorname{div}\) is
\[
\delta_{k\ell}\partial_m h_s+
\int_s^\infty\partial_k\partial_\ell\partial_m h_b\,db,
\]
as follows by Fourier transformation. Now \(\|\partial_k h_s\|_1=(\pi s)^{-1/2}\) and \(\|h_s\|_{5/4}\le(4\pi s)^{-3/10}\). Splitting \(h_s\) into two equal heat steps and putting the derivative on one gives \(\|\partial_m h_s\|_{5/4}\le s^{-4/5}\). Splitting into four equal steps and putting one derivative on each of three factors gives \(\|\partial_k\partial_\ell\partial_m h_b\|_{5/4}\le8b^{-9/5}\). Integration bounds the component kernel by \(11s^{-4/5}\) in \(L^{5/4}\). Spatial Young and Hölder therefore bound the output at time \(t\) by
\[
27\cdot11\,\nu^{-4/5} JF(t),\qquad
JF(t)=\int_0^\infty r^{-4/5}F(t-r)\,dr,\qquad
F(t)=\|a(t)\|_5\|b(t)\|_5,
\]
where \(F\) is zero at negative times. The factor \(27\) sums all component triples.

For completeness, \(\|JF\|_5\le24\|F\|_{5/2}\). Indeed, with \(M\) the centered time maximal operator, split the integral at \(R>0\). Integration by parts using \(\int_0^r F(t-s)\,ds\le2rMF(t)\) bounds the near part by \(10R^{1/5}MF(t)\). Hölder bounds the far part by \(3^{3/5}R^{-1/5}\|F\|_{5/2}\). Balancing the powers gives \(JF(t)\le12\sqrt{MF(t)\|F\|_{5/2}}\). The interval covering bound \(|\{MH>\lambda\}|\le3\|H\|_1/\lambda\), applied to \(H=F1_{\{F>\lambda/2\}}\) at level \(\lambda/2\), gives by layer integration
\[
\|MF\|_{5/2}^{5/2}\le 10\cdot2^{3/2}\|F\|_{5/2}^{5/2}
\le 4^{5/2}\|F\|_{5/2}^{5/2}.
\]
This proves the claimed time bound. Finally, \(\|F\|_{5/2}\le\|a\|_{L^5_{t,x}}\|b\|_{L^5_{t,x}}\) and \(27\cdot11\cdot24<7200\). Zero-extension of inputs and restriction of outputs preserve this upper bound for every history-to-slab operator.

**Lean evidence.** The exact proof text for `increment_bound`, `increment_lipschitz`, `slab_solve`, `causal_certificate`, and `dyadic_certificate` is the unchanged turn-4 block. No error was reported in any of those declarations. In particular, the main certificate proved there, in the `Causal` section with its preceding definitions, was:

```lean
theorem dyadic_certificate [∀ i, CompleteSpace (X i)]
    (B : ∀ j i, X i →L[ℝ] X i →L[ℝ] X j) (d w : ∀ j, X j)
    (N : ℕ) (K δ : ℝ) (W : ℕ → ℝ)
    (hK : 0 ≤ K) (hδ : 0 ≤ δ)
    (hB : ∀ j < N, ∀ i ≤ j, ‖B j i‖ ≤ K)
    (hw : ∀ i < N, ‖w i‖ ≤ W i) (hW : ∀ i < N, K * W i ≤ 1/8)
    (hd : ∀ i < N, ‖d i‖ ≤ δ) (hcap : K * (δ * 2^N) ≤ 1/8) :
    ∃ e : ∀ j, X j, ∀ j < N, ‖e j‖ ≤ δ * 2^(j+1) ∧
      e j = (d j + past B w e j) + increment (B j j) (w j) (e j) := by
  let R (i : ℕ) : ℝ := δ * 2^(i+1)
  have hr (i : ℕ) : 0 ≤ R i := by dsimp [R]; positivity
  have hKR (i : ℕ) (hi : i < N) : K * R i ≤ 1/8 := by
    apply le_trans _ hcap
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hi) hδ) hK
  have hterm (i : ℕ) (hi : i < N) :
      K * (2 * W i * R i + (R i)^2) ≤ δ * 2^i := calc
    _ = (2 * (K * W i) + K * R i) * R i := by ring
    _ ≤ (1/2 : ℝ) * R i := by
      apply mul_le_mul_of_nonneg_right _ (hr i)
      linarith only [hW i hi, hKR i hi]
    _ = _ := by simp only [R, pow_succ]; ring
  have hsum (n : ℕ) : δ + ∑ i ∈ Finset.range n, δ * 2^i = δ * 2^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ← add_assoc, ih, pow_succ]; ring
  apply causal_certificate B d w N K W R hB hw (fun i _ => hr i)
  · intro j hj
    calc
      _ ≤ δ + ∑ i ∈ Finset.range (j+1), δ * 2^i :=
        add_le_add (hd j hj) (Finset.sum_le_sum fun i hi =>
          hterm i (lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hj))
      _ = R j := hsum (j+1)
  · intro j hj
    nlinarith only [hW j hj, hKR j hj]
```

Turn 5 also checked the declarations through `last_slab_time_mass_le`. It did **not** finish `heat_time_mass` or `gaussian_certificate_caps`: the affine derivative proof had a type mismatch, and `|A|*G` triggered a parser error. No combined file compiled cleanly; every run encountered the earlier supplied-library error at `eLpNorm_mono_ae hmajor`, where this Mathlib version expects a measurability argument first.

The line works as an *a posteriori* certificate. Its unresolved step for \(P\) is not estimating this Gaussian trial more sharply: it is producing a trial of sufficiently small **full mild defect** for arbitrary admissible data on every finite horizon. Subdividing time controls the trial norm on each slab but does not establish that defect bound.
