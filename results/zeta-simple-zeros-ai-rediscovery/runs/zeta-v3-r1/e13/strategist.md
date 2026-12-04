[
  {
    "idea": "Attack the shifted mollifier diagonal prime by prime. For the sum over hm = kn with weight μ(h)μ(k)h^(−1/2−u)k^(−1/2−v)m^(−1/2−α)n^(−1/2−β), the arithmetic factor remaining after extracting the zeta factors has an exact bilinear cancellation.",
    "why": "At scaled shifts of size 1/log T, this gives a uniform O(1/log² T) error for the arithmetic factor. It addresses an actual term in the mollified moment, independently of the numerical optimization and the off-diagonal spacing estimates.",
    "compute": "Set X=p^(−1−u−β), Y=p^(−1−v−α), Z=p^(−1−u−v). Sum the four possible p-adic valuations of the squarefree pair (h,k). After extracting ζ(1+α+β)ζ(1+u+v)/(ζ(1+u+β)ζ(1+v+α)), prove the exact residual identity Aₚ−1 = −(Z−X)(Z−Y)/((1−X)(1−Y)). On the polydisc of radius 1/16, bound its norm by C·|u−α|·|v−β|·(log p)²/p^(7/4).",
    "progress_signal": "A Lean lemma for the local factor followed by a finite-product bound uniform in the prime cutoff; summability then gives A = 1 + O(|u−α|·|v−β|). Only the residual product is asserted to converge at zero shifts. This does not yet bound the off-diagonal."
  },
  {
    "idea": "Detect simple line zeros by an exact signed-curvature integral. For λ>0 set g(v)=v/√(λ²+v²). For a real analytic F and a C¹ cutoff 0≤φ≤1 vanishing at the endpoints, prove −∫ sign(F)·(φ·g(F′))′ = 2∑ᵣ φ(r)g(|F′(r)|), summed over the interior simple zeros.",
    "why": "At a simple zero, the jump of sign(F) has the sign of F′, so its contribution is positive. An even-order zero has no jump; an odd multiple zero has a jump but g(F′)=0 there. Thus the integral is at most twice the simple count, without a sublevel limit or a charge for each stationary point.",
    "compute": "First telescope the fundamental theorem of calculus over a finite ordered zero list, using constant sign on each complementary interval. Test the endpoint signs and weights on F(t)=t(t−1)²(t−2)³ over [−1,3]: only t=0 should contribute. Then specialize to the real Hardy Z function, whose nonvanishing phase factor preserves simple zeros.",
    "progress_signal": "A finite-height Lean inequality with the actual simpleCriticalZeroCount on the right. The remaining analytic target is explicit: lower-bound this signed integral by 2(κ−ε)·zeroCount T for suitable cutoffs and scales. The identity alone claims no positive κ."
  },
  {
    "idea": "Use third-order flatness to turn a single small-value statistic into a bound for spoiled sign changes. Rescale each disjoint height cell to [0,1] and divide its real Hardy function by a positive local amplitude so that |f‴|≤6. Let J count cells with opposite endpoint signs and Eⱼ={x : |fⱼ(x)|≤1/64}.",
    "why": "A sign-changing analytic cell with no simple zero contains an odd zero of order at least three. At that root r, Taylor's theorem gives |fⱼ(x)|≤|x−r|³. Consequently Eⱼ occupies at least 1/4 of the cell, even if r is near an endpoint. This uses neither a lower bound for a sampled slope nor a global derivative moment.",
    "compute": "Formalize the normalized Taylor bound and the clipped-interval length bound, then sum over cells to obtain J ≤ simpleCriticalZeroCount T + 4∑ⱼ volume(Eⱼ), with real-valued lengths. Test the statistic J/M − 4·meanⱼ volume(Eⱼ) on blocks of M cells of width comparable to 1/log T, using the same amplitude normalization for the derivative and sublevel estimates.",
    "progress_signal": "The finite-block inequality is independently checkable. If the statistic is eventually at least q>0 and M≥d·zeroCount T, it gives κ=dq. A numerical block can test whether the subtraction leaves a margin; it cannot establish that the margin persists."
  }
]
