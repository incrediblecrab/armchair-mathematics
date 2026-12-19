[
  {
    "idea": "Search asymmetric six-clique paths first. Replace the vertices of P₆ by cliques of positive sizes w₁,…,w₆ and join consecutive cliques completely. Start with w₁+w₂=w₅+w₆=k, but vary w₂ versus w₅ and w₃ versus w₄ independently.",
    "why": "The two end pairs induce disjoint cliques, so λ₂+1 ≥ min(w₁+w₂,w₅+w₆). This gives a cheap exact target before any spectral calculation. The supplied symmetric near-equality slices approach from above; none is a counterexample.",
    "compute": "Set w₀=w₇=0 and dᵢ=wᵢ₋₁+wᵢ+wᵢ₊₁−1. Then R=Σwᵢ/2−(1/2)Σᵢ₌₁⁵ wᵢwᵢ₊₁(1/√dᵢ−1/√dᵢ₊₁)². For the quotient of A+I use P₀=1, P₁=x−w₁ and Pⱼ=(x−wⱼ)Pⱼ₋₁−wⱼ₋₁wⱼPⱼ₋₂. All omitted eigenvalues of A+I are zero.",
    "progress_signal": "A tuple with R<min(w₁+w₂,w₅+w₆) is already a certificate. Otherwise exhibit a rational x>R and at least two sign changes in P₀(x),…,P₆(x), choosing x away from zeros. This certifies strict violation using only a radical comparison and rational arithmetic."
  },
  {
    "idea": "Test satellite cliques on two matched port cliques. Each half has a port Kₚ joined to a Kₖ and to b disjoint copies of K_q; join the opposite ports completely. Use p,b≥1 and 1≤q≤k, k≥2.",
    "why": "This has the cheapest exact spectral test: one increasing scalar function, with no root isolation. Taking b≥1 avoids repeating the satellite-free dumbbell. In particular, q=1 raises port degrees without introducing any internal satellite edges.",
    "compute": "Put D=2p−1+k+bq, d=p+k−1, e=p+q−1. Then R=p(2p−1)/D+k(k−1)/d+bq(q−1)/e+2pk/√(Dd)+2pbq/√(De). The even adjacency block is a positive rank-one update of the odd block. Thus λ₂+1 is the unique root above k of F(x)=x−pk/(x−k)−pbq/(x−q).",
    "progress_signal": "Give an integer tuple with either R≤k or both R>k and F(R)<0. Either test is an exact certificate; F(R)=0 is equality, not a violation."
  },
  {
    "idea": "Search cloned biregular port connectors with one four-cell calculation for both the binary-incidence and Paley proposals. Join K_a and K_b to their respective independent port sets. Clone each left label p times and each right label r times, lifting every connector edge completely.",
    "why": "Unequal multiplicities can change the degrees on opposite ends of every cut edge. Choose a and b to keep the two isolated halves' Perron roots close. Unlike a quotient-only search, this also tests whether a nonconstant connector eigenvector supplies the violation.",
    "compute": "For a connector with v labels per side and degree d, the quotient in core–ports–ports–core order has diagonal (a−1,0,0,b−1), superdiagonal (pv,rd,b) and subdiagonal (a,pd,rv). With cell sizes n=(a,pv,rv,b) and row sums Dᵢ, R=(1/2)Σᵢⱼ nᵢQᵢⱼ/√(DᵢDⱼ). Exactly, λ₂=max(λ₂(Q),√(pr)σ). For nonzero binary h-vectors joined by dot product 1, (v,d,σ)=(2ʰ−1,2ʰ⁻¹,√(d/2)). For prime v≡1 mod 4 with nonzero-square differences, d=(v−1)/2 and σ=(√v+1)/2.",
    "progress_signal": "Record the connector and parameters with either √(pr)σ>R−1 or a quartic Sturm count of at least two quotient roots strictly above R−1. A small singular-value ratio alone is not evidence of violation."
  },
  {
    "idea": "Screen paired-clique Godsil–McKay switches by a rational bound before computing eigenvalues. On each side split K_k into B₀,B₂,B₃ of sizes k−p−q,p,q and K₃ₛ into X₁,X₂,X₃ of size s each. Join B₀ to all local X; join Bⱼ to local X₂,X₃ and opposite Xⱼ for j=2,3. Switch on the union of the two X cliques.",
    "why": "Switching preserves λ₂, so only the smaller of the two R values matters. Here a single signed test vector gives a certificate threshold without root isolation, even when the switched orientation has the smaller index.",
    "compute": "Take positive integers s,p,q with k>p+q and put K=k+3s. Compute both indices by cell edge counts and let R* be the smaller. In the original graph the vector ±1 on the two sides is orthogonal to the Perron vector and gives λ₂+1 ≥ K−4s(p+q)/K. For an exact fallback, side exchange splits the original twelve-cell quotient into even and odd six-cell blocks; all within-cell contrasts have eigenvalue −1.",
    "progress_signal": "R*<K−4s(p+q)/K certifies the lower-index orientation immediately. If that fails, count roots above R*−1 across both six-cell blocks with multiplicity; two suffice. State which orientation realizes R*."
  },
  {
    "idea": "Test line graphs of leaf-decorated K₂,ₜ with unequal hubs. Attach aᵢ≥1 leaves to hub i and r≥1 leaves to each of the t≥2 common neighbors, then take the line graph.",
    "why": "The equal-hub, fixed-t, r=1 slice approaches equality from above. Unequal hub sizes change the spectral threshold as well as the edge weights. The repeated connector branches must be counted: the six-cell quotient alone can miss the second eigenvalue.",
    "compute": "Put hᵢ=aᵢ+t and zᵢ=hᵢ+r. For each root vertex sum 1/√(de) over unordered pairs of incident edges, where d,e are their line-graph degrees. The degree multisets are aᵢ copies of hᵢ−1 and t copies of zᵢ at hub i, and {z₁,z₂} plus r copies of r+1 at each common neighbor. For the root graph's signless Laplacian set fᵢ=(x−hᵢ)(x−1)−aᵢ and g=(x−r−2)(x−1)−r. Count the roots of f₁f₂g−t(x−1)²(f₁+f₂), together with t−1 copies of the roots of g; remaining leaf contrasts have eigenvalue 1.",
    "progress_signal": "Exhibit parameters with at least two roots strictly above R+1, counted with multiplicity. The unsigned incidence identity gives λ₂(line graph)=q₂−2, so the threshold is R+1, not R−1."
  },
  {
    "idea": "Test one-bridge Godsil–McKay dumbbells. Split a clique X into four size-s cells X₀,…,X₃ and a clique Y into U,B₁,B₂,B₃. Join U to all of X and Bᵢ to X₀∪Xᵢ. Add one bridge from U to a third clique Z, then switch the half-neighborhoods on X.",
    "why": "This switch can lower R at fixed spectrum, but its demonstrated index drop and its near-equality limit occur in different parameter regimes. Rank it behind the paired switch: the search must make both effects occur at the same tuple. Start with |Z| close to the spectral radius of the X∪Y lobe plus one.",
    "compute": "Use positive cell sizes, |U|≥2 and |Z|≥3. Split U and Z at their bridge endpoints to obtain eleven clique cells. For sizes nᵢ form Qᵢᵢ=nᵢ−1 and Qᵢⱼ=nⱼ on joined cells, zero otherwise. Compute each orientation's R=(1/2)Σᵢⱼ nᵢQᵢⱼ/√(DᵢDⱼ) from its row sums Dᵢ. Only one spectrum is needed, since the switch is cospectral and all omitted modes are −1.",
    "progress_signal": "For the lower-index orientation give the cell sizes, exact R, and a rational x>R−1 for which diag(nᵢ)(Q−xI) has at least two positive eigenvalues by exact inertia. A strict drop under switching without this threshold crossing is not a counterexample."
  }
]
