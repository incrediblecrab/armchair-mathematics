{
  "action": "swarm",
  "reason": "The definitions give a short exact recurrence that works both on enumerated lattices and on large families with symmetry. Search both: small matroids can reveal the first failing rank, while parameterized families can expose failures that require many points.",
  "hypothesis": {
    "idea": "Test truncations of direct sums of uniform matroids with unequal block sizes, alongside sparse paving matroids, graphic matroids, and finite geometries as independent comparisons.",
    "why": "Unequal blocks let different ranks contribute very different Möbius weights. Varying one block size at fixed rank tests a regime that a catalog of small matroids would miss.",
    "compute": "Set A_st=(-1)^d μ(s,t), where d is the rank gap. The twisted kernel is (A^rev)A^(-1), so the definitions give H*=A(I-W)^(-1), with W_st=A_st(x+⋯+x^(d-1)) for d≥2 and zero otherwise. Compute H*=A+H*W by increasing rank gap, grouping flats by block counts where possible. Test exact polynomials by counting the negative roots of their squarefree parts with Sturm's theorem. For any failure, retain the explicit matroid and parameters, then independently recompute its polynomial by the original reduced-kernel inversion."
  }
}
