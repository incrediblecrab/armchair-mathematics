{
  "action": "deepen",
  "reason": "The missing relations in the two-row blocks all lift, so they are not counterexamples. The same residue profile has untested shapes with three to five parts. These can be tested directly for a rank jump, prioritizing the swap sectors where the known relations did not span.",
  "hypothesis": {
    "idea": "For G(3,5) with ordered residues (0,0,1,1,2), a classical relation may fail to lift in a shape with at least three parts at total degree 16 or 19.",
    "why": "In each shape and swap sector, the formal rank increase is at most Δ = rank J − rank A − rank(JK): tagged cancellations and Koszul relations both lift. Thus Δ = 0 rules out a jump, while Δ > 0 identifies a block worth testing without treating the deficit as evidence of failure.",
    "compute": "Use five rows and enumerate partitions of 16 and 19 with three to five parts. Test (−,+) and (−,−) first, then both remaining swap sectors. Skip blocks with full classical target rank or Δ = 0. For survivors, screen at q = 1,2 modulo 65537. Certify any candidate with the exact rational classical rank R and a nonzero (R+1)-minor at the chosen q, recording the shape, sector, ordered bases, minor indices, and determinant residue. For equal sampled ranks, use elimination over ℚ(q) before declaring the block settled."
  }
}
