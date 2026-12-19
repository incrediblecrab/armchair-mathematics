{
  "action": "deepen",
  "reason": "Search binary Cayley graphs backwards from the second eigenspace. This makes the weight enumerator an exact rejection test before constructing a graph, and reaches nonantipodal coset graphs without guessing their intersection arrays.",
  "hypothesis": {
    "idea": "A projective binary linear code with a sufficiently large jump in its upper weights may yield a counterexample when its minimum-weight words are used as Cayley generators.",
    "why": "For a distance-regular Cayley graph on F₂^m, let T be the characters attaining θ₁ and put w(x)=#{t∈T:t(x)=−1}. The spectral projector gives u_i=1−2w(x)/|T| at distance i. Since the θ₁ cosines strictly decrease, the distinct weights 0=w₀<w₁<⋯<w_d are already in distance order, the neighbors of zero are exactly the minimum-weight words, and R_i=i²w₁/w_i. Thus the weight list determines both the only candidate graph and whether it is worth verifying.",
    "compute": "Screen projective binary codes with at least five nonzero weights. For a reproducible batch, take spanning T⊂F₂^m\\{0} formed from single multiplicative orbits through m=20, then unions of two or three orbits at subgroup index ≤32, modulo scalar and Frobenius equivalence. Compute weights by exact Walsh transforms. Keep only lists with i²/w_i strictly above both endpoint ratios for some d/2<i≤d−2. For each survivor set S={x:w(x)=w₁}; verify that S spans, that the characters attaining the second adjacency eigenvalue are exactly T, and that neighbor counts on the proposed weight shells give a distance-regular intersection array. Report a witness only after all three checks."
  }
}
