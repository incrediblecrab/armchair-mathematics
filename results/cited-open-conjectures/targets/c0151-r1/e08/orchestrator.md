{
  "action": "deepen",
  "reason": "For ω=4 and χ≤5, Ando–Lin already rules out a violation unless D=3n²/4−2m<3n²/64. A partition certificate that credits unequal part sizes as well as missing cross edges could close this window. Even partial coverage would exclude a density interval for every K₅-free graph, independently of the flag calculation.",
  "hypothesis": {
    "idea": "Use the negative part of the complete four-partite graph on an optimized partition as the PSD correction. Test whether this certifies (3) throughout 0≤D<3n²/64.",
    "why": "Near Turán density, quantitative stability gives a partition with I=O(D^{3/2}/n) internal edges and part sizes n/4+O(√D). For that partition the proposed certificate gives s⁺≤9n²/16−D/2+O(D^{3/2}/n). The negative linear term is the key: the cost of internal edges is lower order.",
    "compute": "For partition sizes nᵢ, let ρ solve Σᵢ nᵢ/(ρ+nᵢ)=1, put aᵢ=nᵢ/(ρ+nᵢ), and set bᵢⱼ=(1−aᵢ)(1−aⱼ)/(1−Σₖaₖ²). The exact upper bound is ρ²+2Σᵢ(1+2bᵢᵢ)Iᵢ−2Σᵢ<ⱼ(2bᵢⱼ−1)Fᵢⱼ, where Iᵢ counts internal edges and Fᵢⱼ missing cross edges. Verify it by Frobenius projection, then use an explicit stability bound to certify a numerical interval D≤cn² and compare c with 3/64. If a gap remains, test integer blow-ups of the 14-cell circular core there; failure of the partition bound alone is not a counterexample."
  }
}
