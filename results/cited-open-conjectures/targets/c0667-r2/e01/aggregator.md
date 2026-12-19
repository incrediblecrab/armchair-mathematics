[
  {
    "idea": "Search mirrored leaf splits first. On the spine 0,...,L put a leaves at each endpoint and b leaves at d and L−d, with a,b≥1 and 1≤d<L/2. The order is n=L+1+2(a+b). Start with d=1, then try b=1 or a=1 before the full sweep.",
    "why": "At d=1, varying the split at fixed a+b interpolates between two adjacent same-order comets. Prioritize orders where those comets nearly tie for best. This family also covers rooted double-star ends, inward leaf displacements, and setback hubs: when a=1, each inner hub has an outward arm of length d+1.",
    "compute": "For all entries use the proposed window 21≤n≤199. Set p₀=1, p₁=x, pⱼ=xpⱼ₋₁−pⱼ₋₂. For a spine P with marked sites H, leaf counts cᵢ and W=Σcᵢ, its characteristic polynomial is Σ_{U⊆H}(−1)^|U| x^(W−|U|) (∏_{i∈U}cᵢ)(∏_{K component of P−U}p_|K|). The split needs only 16 terms. Cache every comparator C(j,n−2j), 0≤j≤floor((n−2)/2), by the same formula with only the endpoints marked, using pₙ for j=0.",
    "progress_signal": "For this and every later entry, Sturm-isolate the two largest eigenvalues with multiplicity. A certificate is an explicit parameter tuple and rational intervals [lᵢ,uᵢ] proving u₁(T)−l₂(T)<minⱼ(l₁(Cⱼ)−u₂(Cⱼ)). Beating just the two adjacent comets is not enough; an exact tie is not a win."
  },
  {
    "idea": "Test multiple matched subdivisions. At each endpoint of an m-vertex path attach a leaves and b two-edge arms, with m≥2, a≥0, b≥2 and n=m+2a+4b. The single-arm case is already in the first entry.",
    "why": "A two-edge arm contributes x/(x²−1) at its hub, strictly between one and two leaves' contributions for x>2. This tests finer tuning of the end strength without breaking reflection symmetry. At fixed n only a and b need scanning.",
    "compute": "Put D=x^a(x²−1)^b and h=a/x+bx/(x²−1). The full characteristic polynomial is D²(pₘ−2h pₘ₋₁+h²pₘ₋₂). Cancel symbolically before root isolation so eigenvalues at poles are retained.",
    "progress_signal": "Start with b=2 near a switch in the best comet parameter. Discard a tuple as soon as its lower gap bound exceeds one comet's upper bound; certify a survivor against the entire cached list."
  },
  {
    "idea": "Move a mirrored pair of longer grafts along the spine. On 0,...,L put k≥2 leaves at each endpoint and attach an s-edge pendant path at each of d and L−d, with s≥2, 1≤d<L/2 and n=L+1+2k+2s.",
    "why": "Varying d changes where each graft couples to the spine without changing the order, hub separation or graft size. The restrictions remove duplicates: s=1 is a displaced leaf pair, and d=0 gives setback hubs.",
    "compute": "Start with zᵢ=x at every spine site. Subtract k/x at the endpoints and pₛ₋₁/pₛ at the graft sites. Set Q₋₁=0, Q₀=1 and Qᵢ₊₁=zᵢQᵢ−Qᵢ₋₁ for i=0,...,L. The full characteristic polynomial is x^(2k)pₛ²Q_{L+1} after cancellation. Bare spine runs reuse the path recurrence.",
    "progress_signal": "At fixed n,k,s, compare placements d against the same cached best comet. Start with s=2, the cheapest graft not already tested as a leaf displacement."
  },
  {
    "idea": "Join two identical depth-two crowns by an L-edge path. Each crown root has a children, each bearing b leaves; take a,b≥2, L≥1 and n=L+1+2a(b+1).",
    "why": "An isolated crown has radius √(a+b), but its root carries only a/[2(a+b)] of the squared unit Perron mass. That could weaken coupling through the connector. Crowns cost more vertices than split hubs, but their spectrum compresses exactly.",
    "compute": "Use squared edge weights (b,a,L copies of 1,a,b) in D₀=1, D₁=x, Dⱼ₊₁=xDⱼ−wⱼDⱼ₋₁. The full characteristic polynomial is x^[2a(b−1)](x²−b)^[2(a−1)]D_{L+5}. This covers both connector parities; b=1 would duplicate the all-two-edge-arm case above.",
    "progress_signal": "Start with small crowns satisfying a+b>4, so their isolated radius exceeds 2 while leaving a long connector. Use the full polynomial for the top-two comparison, not just the level-symmetric factor."
  },
  {
    "idea": "Test three or more identical crowns around a center. Grow d≥3 paths of t≥1 edges from the center; give each endpoint a≥2 children with b≥1 leaves each. The order is n=1+d[t+a(1+b)].",
    "why": "Deleting the center gives identical branches, which determines λ₂ exactly. This is cheaper per tuple than the order suggests, but lower priority: a third branch spends vertices that a two-ended tree can use for separation. The d=2 cases are already covered.",
    "compute": "Set m=t+2, F₁=x, F₂=x²−b, F₃=x(x²−a−b), and Fⱼ=xFⱼ₋₁−Fⱼ₋₂ through j=m. Write r for the largest real root. Level symmetry gives λ₁=r(xFₘ−dFₘ₋₁); interlacing after center deletion gives λ₂=r(Fₘ). Isolate those two roots separately.",
    "progress_signal": "Test d=3 first. A strict win requires the certified difference of these two roots to fall below every same-order comet gap. A sweep with no win excludes only the tested tuples, not the conjecture."
  }
]
