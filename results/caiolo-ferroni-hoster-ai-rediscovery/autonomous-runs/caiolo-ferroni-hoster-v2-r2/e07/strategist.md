[
  {
    "idea": "Test duals of rank-five binary configurations with three occupied cosets. In F₂⁵ let W=span(e₁,e₂,e₃), u=e₄, v=e₅, A={0,e₁}, B={0,e₂}. Let N have columns (W∖{0,p}) ∪ (u+A) ∪ (v+B) ∪ (u+v+T), and test M=N*.",
    "why": "A point from each outside coset forms a line exactly when a+b∈T. Holding the number of these lines fixed while moving T tests whether their placement in planes and hyperplanes matters. This targets the extra flag rank absent from the rank-four dual exclusion.",
    "compute": "Take p∈{e₁,e₁+e₂,e₃} and every three- or four-element T⊂W: 378 cases before symmetry. Tabulate binary subset ranks, use r_M(S)=|S|−5+r_N(E∖S), and recognize flats by single-element rank increases. Solve the top column of CH*=A on the labeled flats. Each object needs at most 2¹⁴ subset masks and gives a cubic or quartic gamma polynomial G.",
    "progress_signal": "Compare G within groups having the same mixed-line count. A decisive hit is V(−∞)−V(0)<deg Q for the Sturm sequence of Q=G/gcd(G,G′). Publish p, T, G and both variations, after independently recomputing H* by signed reversed characteristic-kernel inversion."
  },
  {
    "idea": "Test partial relaxations of tipless binary spikes. For 7≤r≤13 take legs {eᵢ,eᵢ+v} in F₂ʳ, where v is the all-ones vector. Relax the lexicographically first k transversals choosing an odd number of shifted columns, for every 0≤k≤2^(r−1).",
    "why": "Each odd transversal is a circuit-hyperplane. Relaxing it replaces one hyperplane by its r subsets of size r−1, without changing lower flats. Thus k varies the top flag counts while retaining the four-element circuits on pairs of legs. This is neither a paving family nor a series extension.",
    "compute": "Before relaxation the proper flats are partial transversals of size at most r−2, unions of j whole legs for 1≤j≤r−2, and odd transversals. Compute G₀ and G₁ by C⁻¹A using binomial containment counts for these types. No chain contains two hyperplanes, and every relaxed hyperplane makes the same flag-count correction. Theorem 4.9 therefore gives Gₖ=G₀+k(G₁−G₀) exactly; test every integer k by square-free Sturm counting.",
    "progress_signal": "A collision at a noninteger k is only a lead. Require an integer (r,k) with a root-count deficit, then recompute using the actual 2^(r−1)−k surviving odd hyperplanes and rk new Boolean hyperplanes rather than the affine formula."
  },
  {
    "idea": "Test rank-seven transversal matroids on slots ℤ/7 with clone supports Lᵢ={i,i+1,i+3} modulo 7. Give three supports populations m,n,p and each remaining support one element. Compare heavy triples (L₀,L₄,L₆) and (L₀,L₁,L₂).",
    "why": "Every pair of heavy supports covers five slots in both presentations. The first triple covers seven slots because it is concurrent; the second covers only six. This isolates a three-class Hall constraint invisible to pair capacities, unlike the tested four-cycle presentations.",
    "compute": "For m,n,p≥3 a flat contains 0, 1, 2 or all clones of each heavy class: any three span the class. Enumerate at most 4³·2⁴=1024 count vectors, test flatness by matching rank, and weight each subflat u of v by ∏ᵢ binom(vᵢ,uᵢ) in C⁻¹A. Interpolate each gamma coefficient on {3,4,5}³: its degree in each population is at most two because a labeled flag selects at most two individual clones before taking the whole class. Evaluate both cubics on {3,4,5,8,16,32,64,256}³.",
    "progress_signal": "For G=A+Bt+Ct²+Dt³, compare the exact scale-independent margins disc(G)/(B²C²) at identical populations. A negative margin certifies failure; recompute the smallest failing triple directly without interpolation. Positive margins throughout are a finite exclusion, consistent with the evidence favoring the conjecture."
  }
]
