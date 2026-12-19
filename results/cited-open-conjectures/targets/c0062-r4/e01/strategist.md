[
  {
    "idea": "Look for a negative coefficient at a degree where a new power of q starts contributing when k is large. Test λ = (4,3,1), (4,2,2), (3,3,2) against every strictly dominated μ with μ₁ ≥ 3.",
    "why": "The paper's checks support positivity through k = 10. For large k, distinct q-powers in the unnormalized numerator occupy disjoint degree ranges after q = t^k. At the edges of those ranges, one can test infinitely many k exactly rather than sampling a few larger values.",
    "compute": "Compute F(q,t) = ⟨J_λ(q,t),Q′_μ(t)⟩ = Σ fᵢⱼ qⁱtʲ using the ordinary Hall pairing. Skip F = 0 and put B = deg_t F. For each monomial qᴬtᵇ in F, test degrees d = Ak+b+s ≥ 0 for s = −1,0,1. The normalized coefficient is Σ_{ki+j≤d} fᵢⱼ binom(d−ki−j+7,7), since |λ| = 8. For k ≥ max(11,B+3) the summation set is fixed, so this is a polynomial in k of degree at most seven. Isolate its real roots and test the integer points in its negative intervals.",
    "progress_signal": "A negative interval containing an admissible integer gives an explicit k, exponent d, and exact negative coefficient. If none does, these edge degrees are ruled out for every k above the bound, not just the sampled k."
  },
  {
    "idea": "Test overlapping dominance moves at larger size: λ = (r+5,r+1,4), μ = (r+3,r,5,2), for r = 5,6,9,12 and k = 2,3.",
    "why": "The three proper prefix-sum gaps are 2,3,2. Several sequences of box moves can therefore contribute to the same target, but the dominance interval contains at most 3·4·3 = 36 partitions even at size 34. This makes the full coefficient accessible, including its interior degrees.",
    "compute": "Compute the monic Macdonald P_λ(z;t^k,t) in four variables by triangular eigenvector recursion for the first Macdonald difference operator, keeping only monomial partitions in [μ,λ]. By (4.2) and Hall duality, extract [z^μ]Δ_t(z)P_λ(z;t^k,t), expanding each factor of Δ_t in z_j/z_i for i<j. Multiply by ∏_{x∈λ}[k·arm(x)+leg(x)+1]_t to obtain the normalized J coefficient. Dominance triangularity ensures that discarded partitions cannot contribute to this extraction.",
    "progress_signal": "Report (r,k,d) and the negative integer at t^d in the final product, not in an intermediate eigenvector entry. A nonnegative final polynomial excludes every degree for that pair."
  },
  {
    "idea": "Target nearly rectangular two-column μ = (2^a,1^{n−2a}), with a = floor(n/2) or floor(n/2)−1. Use λ = (5,4,3,2,1), (6,4,3,2,1), (6,5,4,2,1), n = |λ|, and k = 2,4,7.",
    "why": "These targets require the most subtractions when inverting the two-column Hall–Littlewood Pieri rule. All the inputs to that inversion can nevertheless be computed together using at most 2^18 binary fillings per source shape.",
    "compute": "Set M_j = [u^{n−j}v^j](ωJ_λ)[(u+v)/(1−t)]. By Macdonald duality this is q^{n(λ′)} times [u^{n−j}v^j] in the modified Macdonald polynomial H̃_{λ′}[u+v;t,q⁻¹]; compute it by the binary HHL filling formula. For j = 0,…,floor(n/2), solve M_j = Σ_{a≤j} GaussianBinomial(n−2a,j−a;t) S_a. This unitriangular system follows from (6.6) applied to e_{n−j}e_j and the duality (2.13). At q = t^k the required coefficient is S_a·(t;t)_a·(t;t)_{n−2a}/(1−t)^n.",
    "progress_signal": "First recover the single-column control a = 0, whose normalized coefficient is t^{k n(λ′)}[n]_t!. A negative coefficient for either target after the same exact normalization gives the certificate (λ,μ,k,d,value); a negative term in S_a alone does not."
  }
]
