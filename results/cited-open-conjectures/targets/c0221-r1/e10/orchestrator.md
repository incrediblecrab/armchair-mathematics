{
  "action": "deepen",
  "reason": "Adding a fifth column gives a targeted test of the eight known relation classes: they lift in isolation, but the fifth-column terms couple them to higher levels. One explicit block tests two copies of those classes at once.",
  "hypothesis": {
    "idea": "Test G(3,5) at ordered residues (0,0,1,2,1), multidegree (8,8), in the sector antisymmetric under swapping columns 1 and 2. The coupling between fifth-column levels may increase the formal rank.",
    "why": "Filter the transpose slot matrix by u₅=(|B₅|−1)/3. Raising any of the first four columns preserves B₅; raising column 5 strictly increases u₅. At level zero, B₅=(1,0) and (0,1) leave exactly the four-column blocks (7,8) and (8,7), each with eight relations not explained by marked and Koszul lifts. At level one, B₅=(2,2) leaves the previously studied (6,6) block. Row interchange exchanges the two level-zero copies, so its two eigenspaces can be tested separately.",
    "compute": "Build all transpose slots of orders 3, 6, 9 and 12; higher orders have no source. In each row-swap eigenspace compute the exact classical rank r, using the filtration for elimination but retaining every fifth-column term. Screen q=1,2,3 modulo 65537 for rank greater than r. If found, record the row and column indices and determinant residue of an (r+1)-minor together with the exact classical rank certificate. If sampled ranks agree, project the eight relations through the higher levels and test for obstructions modulo the full classical image; a nonzero fifth-column term alone is not an obstruction."
  }
}
