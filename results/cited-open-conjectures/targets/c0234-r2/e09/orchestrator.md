{
  "action": "deepen",
  "reason": "The evidence favors the conjecture. Two-gap padding can test the first open F₄ half-length, n=37, with just 26,026 seed-and-gap choices. A success would certify infinitely many lengths, not just 37.",
  "hypothesis": {
    "idea": "Some normalized F₄ witness at n=13 extends to every n=2^s+5, s≥3, by inserting h=2^(s−1)−4 unit weights in each of two fixed cyclic gaps.",
    "why": "Set z=t+t⁻¹. The unit transfer matrix T(1) has eigenvalues t and t⁻¹, so inserting two runs of length h makes the trace A X+B+C/X, where X=t^(2h) and A,B,C are independent of h. At the proposed lengths the target is z⁵(t⁸X+t⁻⁸/X), by Frobenius. After multiplication by X, the difference has degree at most two in X over F₄(t). Thus exact agreement at n=13,21,37 proves the identity for every s≥3.",
    "compute": "For each of the 286 normalized n=13 witnesses, try all 91 unordered pairs of cyclic gaps, allowing the same gap twice. Test Q=z²¹ at h=4, then Q=z³⁷ at h=12 for survivors; h=0 is already certified. For a hit, report the seed and gap indices and verify the resulting 74-cycle directly from (1) at k=70 and 69. A zero count rules out only this padding construction, not the conjecture."
  }
}
