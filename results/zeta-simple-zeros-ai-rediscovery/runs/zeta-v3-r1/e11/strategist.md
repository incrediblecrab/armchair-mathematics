[
  {
    "idea": "Count zeros of the derivative pencil Qλ(z) = P(z) − iλP′(z) in the closed lower half-plane. For a real polynomial P of degree n and λ > 0, the target identity is n − 2·#lower(Qλ) = Σ_{real roots r}(2 − mult(r)) ≤ #simple real roots of P. The closed boundary is essential: a root of multiplicity m leaves m−1 roots on it.",
    "why": "For P(t) = ξ(1/2+it), the pencil becomes ξ+λξ′, and the lower half-plane corresponds to Re(s) ≥ 1/2. A rectangle version with boundary error o(N), followed by an auxiliary zero count ≤ (1/2−δ)N, would give κ = 2δ without assuming that any critical-line zero is simple.",
    "compute": "First formalize the polynomial core. Set D = gcd(P,P′), U = P/D and V = P′/D. Prove U−iλV has no real root for λ > 0. At a real root r of P of multiplicity m, prove V(r) = mU′(r) and U′(r) ≠ 0. Thus the moving root starts with velocity +im; the other m−1 copies belong to D.",
    "progress_signal": "The two coprime-polynomial lemmas are small Lean targets. They reduce the polynomial count to invariance under a homotopy with no real-axis crossings. For ξ, flux through the rectangle caps and the arithmetic bound on the auxiliary count remain explicit obligations."
  },
  {
    "idea": "Bound simple roots from below by clipped variation minus a charge for small critical values. Write C_d(v) = max(−d,min(d,v)) and w_d(v) = max(0,d−|v|), with d > 0. Partition an interval at every interior zero of F′, including stationary inflections.",
    "why": "On each resulting arc, opposite endpoint signs certify a simple root. Otherwise the clipped variation is paid for by an endpoint charge. Summing gives Var(C_d∘F) ≤ 2d·S + w_d(F(a)) + w_d(F(b)) + 2Σ_{F′(c)=0, a<c<b} w_d(F(c)). This also works for F = Z|M|²: a simple root of the product must be a simple root of Hardy Z, even if the mollifier M has zeros.",
    "compute": "Prove the scalar inequality |C_d(p)−C_d(q)| ≤ 2d·1_{pq<0} + w_d(p)+w_d(q), then sum it and use the intermediate value theorem on the disjoint open arcs. For the analytic estimate, sampled clipped variation gives a lower bound, while the critical-value charge can be studied via (2η)⁻¹∫_{|F′|<η} w_d(F)|F″| as η decreases to zero.",
    "progress_signal": "A Lean finite-partition lemma should work on F(t)=t³ without falsely certifying its zero as simple: the charge at t=0 must be retained. The outstanding density estimate is a positive excess of variation over charges on the scale d·N(T)."
  },
  {
    "idea": "Attack the denominator with a prime-free Weil explicit formula using H(z) = ∫₀¹(1−u)²cos(uz) du. The key is to prove positivity throughout a strip, not merely on the real axis, so off-line zeros cannot cancel the zeros being counted.",
    "why": "For T ≥ 2, the angular Fourier support of H(·/T) lies in [−1/T,1/T], below the first prime frequency log 2. At z = (ρ−1/2)/(iT), a strip lower bound Re H(z) ≥ 19/60 for |Re z| ≤ 1 captures every zero up to T with multiplicity. This targets N(T) directly; it does not by itself give a positive κ.",
    "compute": "For |y| ≤ 1/2 set w(u) = (1−u)²cosh(yu). Prove w″ ≥ 0 on [0,1] and integrate twice to get x² Re H(x+iy) = ∫₀¹ w″(u)(1−cos(xu)) du. Handle x=0 directly. For |x| ≤ 1, use cos(xu) ≥ 1−u²/2 and integrate (1−u)²(1−u²/2) exactly.",
    "progress_signal": "The first Lean target is the pair of unconditional kernel bounds: nonnegativity on the whole strip and 19/60 on its central box. With ∫ℝ H = π, the remaining explicit-formula and gamma estimates would give limsup N(T)/(T log T) ≤ 15/19, counting both conjugate ordinates before dividing by two."
  }
]
