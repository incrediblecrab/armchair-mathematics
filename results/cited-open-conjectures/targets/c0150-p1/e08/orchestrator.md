{
  "action": "deepen",
  "reason": "Close the order-25 gap. The search can be split by leaf count without missing a collision across batches, making the 104636890-tree target practical to test in independent runs.",
  "hypothesis": {
    "idea": "No two nonisomorphic 25-vertex trees with the same leaf count have equal stable principal specialization.",
    "why": "Different leaf counts are already separated exactly. At a primitive 24th root ζ, inclusion–exclusion gives [(1−q^24)F(T)] at ζ = −ℓ(T)/(1−ζ): the only contributing forests consist of a 24-vertex component and one isolated leaf. Thus completing every leaf-count batch settles the whole order.",
    "compute": "Enumerate each tree at its unique centroid as a sorted multiset of rooted branches of sizes at most 12 summing to 24. Group by leaf count, not centroid degree. For speed, fix all branches but the largest B, cache L(z^(j+1)U) for their message product U, and dot these values with the coefficients of H_B. Sort the resulting F(T) residues at q=2 modulo 2^61−1 within each leaf batch. Check that the batches total 104636890 trees. For every repeated residue, recover both canonical codes and compare the exact polynomials D_25 F(T); report a counterexample only for distinct codes with identical polynomials."
  }
}
