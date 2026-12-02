{
  "reduction": "No counterexample is established. The first diameter allowed by (2) is d=5 (association-scheme rank 6), with i=3 the only challenger. Put A=1−u₃, B=u₃−u₄, C=u₄−u₅. Failure is exactly 9B>7A and 9(B+C)>16A. Moreover A>1/4: orthogonality gives u₅<0, and splitting a length-5 geodesic into lengths 3 and 2 gives √(1−u₅)≤√A+√(1−u₂)<2√A. Thus increasing graph size cannot help by making A vanish. The infimum of max(B,C)/A compatible with failure is 8/9, approached with B=C just above 8A/9. There is also a diameter-5 exclusion: any graph containing an isometric 5-cube satisfies R₃/R₅≤9/10. On that cube the radial Gram matrix has nonnegative Fourier weights. Only odd character weights contribute to 1−u₅; at weights 1,3,5 the respective contributions per unit Fourier mass to 1−u₃ are 6/5,4/5,2, versus 2 to 1−u₅. This covers every diameter-5 binary linear coset graph: all subsums of the generators on a diameter geodesic form an isometric cube.",
  "extreme_profiles": "A particularly sharp growing-diameter target is a bipartite distance-regular graph with u_{d−j}=−u_j. Write t=θ₁/k and v=u₂=(kt²−1)/(k−1). At i=d−2 the two exact margins, in endpoint order d−1,d, are M₁=(d−2)²(1+t)−(d−1)²(1+v) and M₀=2(d−2)²−d²(1+v). If k,d→∞ and t→τ∈(0,1), their leading coefficients at order d² are τ−τ² and 1−τ². The smaller is maximized at τ=1/2, with coefficient 1/4. For relative score the optimum is instead τ=√2−1, maximizing (1+τ)/(1+τ²) at (1+√2)/2. Consequently d=13 is the first diameter allowing this particular d−2 mechanism in the k→∞ limit: even the optimal ratio is below (11/10)² at d=12, whereas d=13,t=1/2 gives M₁>3/2 and M₀>123/4 at finite k. These are parameter tests, not existence claims. In the boundary regime t=1−L/d+o(1/d), k→∞, the margins drop to order d, with coefficients L−4 and 2L−8. Thus L=4, not merely t→1, is the critical profile.",
  "families": [
    {
      "idea": "Parity doubles from binary quadratic-residue codes, indexed by primes p≡7 mod 8.",
      "why": "This generalizes the length-23 Golay construction, but the entire prime-length family can be filtered without enumerating syndromes.",
      "compute": "Puncture the extended binary quadratic-residue code to obtain B of length p, and let C be its even subcode. Self-duality gives C=B⊥. The minimum weight w of B is odd: transitivity moves a minimum extended word onto the punctured coordinate, reducing its even weight by one. In the coset graph modulo C, θ₁=p−2w. Every minimum-weight character takes value −1 on the all-ones coset, whose distance is w since its representatives are exactly the odd words of B. If the graph is distance-regular, strict cosine decrease forces d=w. Hence B must have exactly w+1 distinct weights, counting zero. Complementation pairs its even and odd weights, so C has exactly e=(w−1)/2 nonzero weights. The coset graph modulo B therefore has at most e+1 eigenvalues and covering radius at most e. Minimum distance 2e+1 makes the radius-e balls disjoint as well: B must be perfect.",
      "progress_signal": "Exact exclusion: by the classification of binary linear perfect codes, the length and dimension (p+1)/2 permit only p=7 (Hamming) and p=23 (Golay). Neither is a counterexample. Increasing the prime cannot improve the Golay near miss."
    },
    {
      "idea": "Quadratic Reed–Muller syndrome graphs on 2^m coordinates: quotient by RM(2,m)⊥, m≥4.",
      "why": "Minimum dual weight 2^{m−2} realizes t=1/2 exactly, the optimum for the smaller unscaled margin.",
      "compute": "Test layer 4 before using the endpoint formulas. The minimum words of RM(2,m)⊥ have weight 8 and are affine 3-flats. Two distinct weight-4 representatives of the same coset must therefore be complementary halves of such a flat. An affine 2-flat has representatives whose union is all 2^m coordinates; four affinely independent points span a unique 3-flat, so their representatives cover just 8 coordinates. These union sizes count inward neighbors.",
      "progress_signal": "The two inward counts are 2^m and 8 for every m≥4. The optimal eigenvalue ratio is real, but distance-regularity fails throughout the family."
    },
    {
      "idea": "Cartesian powers of the length-23 Golay parity double, with n≥2 factors.",
      "why": "These cross the critical boundary: d=7n, k=23n, θ₁=23n−14, so d(1−t)=98/23>4.",
      "compute": "The second-eigenspace kernel is the average of the factor cosines. Its values at d and d−1 are −1 and −1+14/(23n). At d−2, put one unit of distance deficit in each of two factors; the value is −1+28/(23n). The resulting pairwise margins against d−1 and d are respectively 42n/23+6−28/(23n) and 84n/23+8, both strictly positive.",
      "progress_signal": "This realizes both desired signs but is not a certificate for the conjecture. Layer 4 has 20 inward neighbors for a distance split of 4 in one factor and only 3+1=4 for a split of 3 and 1. The distinction persists for every n."
    },
    {
      "idea": "Binary cubes Q_d as a realized near-tie control.",
      "why": "They retain distance-regularity and antipodal symmetry at unbounded diameter, but have L=2 rather than L>4.",
      "compute": "Here k=d, θ₁=d−2 and u_i=1−2i/d, hence S_i=i and R_i=i. The best interior score divided by the winning endpoint score is exactly 1−2/d.",
      "progress_signal": "The relative gap tends to zero strictly from below. Near equality alone is therefore not evidence of failure; the distance-regular families considered here favor the endpoint conjecture."
    }
  ]
}
