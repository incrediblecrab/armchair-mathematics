[
  {
    "idea": "Count simple crossings of Hardy’s real Z-function by an ordinary integral over heights, without sampling derivatives at zeros.",
    "why": "Let F be Hardy’s Z-function, A(u) = (2/π) arctan(u/λ) for λ > 0, and let 0 ≤ w ≤ 1 be C¹ and vanish at 0 and T. Then −∫₀ᵀ sign(F(t)) (w(t)A(F′(t)))′ dt equals 2∑ₚ w(p)|A(F′(p))| over simple zeros in (0,T). At a multiple zero, A(F′(p)) = 0, even if F changes sign there. Thus the integral is at most 2·simpleCriticalZeroCount T.",
    "compute": "First formalize the identity for a real C² function with one interior zero: split the integral there and apply the fundamental theorem of calculus on each side. Then telescope over a finite ordered zero list. The cutoff eliminates endpoint terms even when F(T) = 0.",
    "progress_signal": "A Lean lemma giving the integral lower-bound criterion for the original numerator. An eventual integral lower bound of zeroCount T / 10 would give κ = 1/20; that analytic estimate is the remaining target."
  },
  {
    "idea": "Penalize collisions of ordinates globally with a nonnegative Fejér kernel instead of locating individual zeros.",
    "why": "List all N zeros up to T with multiplicity. A singleton ordinate must be a simple line zero by reflection. An ordinate occupied by m ≥ 2 entries contributes m(m−1) ≥ m ordered off-diagonal collisions. Hence for any K ≥ 0 with K(0) = 1, the energy E = ∑ⱼₖ K(γⱼ−γₖ) satisfies 2N ≤ simpleCriticalZeroCount T + E.",
    "compute": "Prove the finite collision inequality by grouping equal ordinates. Then take K(x) = |L⁻¹∑ᵣ exp(irτx)|² for 0 ≤ r < L and expand E as L⁻²∑_{|d|<L}(L−|d|)|∑ⱼ exp(idτγⱼ)|². Both steps are finite identities and allow L and τ to depend on T.",
    "progress_signal": "A Lean reduction in which an eventual E ≤ 19N/10 gives κ = 1/10. The required energy estimate must cover ordinates of all strip zeros unconditionally; an RH-based pair-correlation estimate would not suffice."
  },
  {
    "idea": "Bound the denominator one unit slab at a time by disk Jensen, independently of any numerator estimate.",
    "why": "For u ≥ 4, every strip zero with |γ−u| ≤ 1 lies within radius 5/2 of 2+iu, and the concentric radius-3 disk avoids the pole. If B(u) counts the slab with multiplicity and M(u) is the disk maximum of |ζ|, Jensen gives B(u) log(6/5) ≤ log(4M(u)), using |ζ(2+iu)| ≥ 1/4.",
    "compute": "Prove the center bound first: |ζ(2+iu)−1| ≤ 1/4 + ∑_{n≥3} 1/[n(n−1)] = 3/4 by the Dirichlet series and telescoping. Then formalize the disk inclusion and compare the slab’s analytic orders with the nonnegative terms of Jensen’s sum.",
    "progress_signal": "The center bound and slab inequality are concrete Lean milestones. A polynomial upper bound on M(u) would then give B(u) = O(log u) and, after handling the fixed bottom slab, zeroCount T = O(T log T). This isolates what is needed to convert an absolute simple-zero count into a proportion."
  }
]
