{
  "action": "team",
  "reason": "Mixed column residues are untested with multiple variable sets. Start with the suggested parity block, then vary residue diversity and row count independently. Balanced weights detect any loss at their total degree within the chosen residue block.",
  "hypothesis": {
    "idea": "A classical rank dependency may fail when columns with different residues acquire different lowering coefficients.",
    "why": "In divided powers, lowering to column exponent B has coefficient 1+q|B|. Mixed residues distinguish columns even at their minimum totals. The equal-residue tests did not probe this effect, and the unequal-residue one-set tests did not probe mixed derivatives.",
    "compute": "Test three blocks in parallel: (1) G(2,4), residues (1,1,0,0), weight (5,5); (2) G(3,3), residues (0,1,2), weights (5,4) and (6,6); (3) G(2,4), residues (1,1,0,0), weight (4,3,3), the three-row test at the same total degree as (1). Stack all applicable positive orders divisible by m. For (1) and (3), split by the two swaps of equal-residue columns. Compute each exact classical rank r over Q, then screen at q=1 and 2 modulo 65537. If a rank exceeds r, retain the indexed (r+1)-minor, its nonzero modular determinant, and the exact classical rank certificate. Treat equal sampled ranks as inconclusive."
  }
}
