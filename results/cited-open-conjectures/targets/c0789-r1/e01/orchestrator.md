{
  "action": "team",
  "reason": "The antipode pairs reduce the search to an exact linear system over F₂ for each candidate design. The first three block sizes above the known examples that survive the determinant tests are k=6, 9, 11, so they give three concrete parallel searches.",
  "hypothesis": {
    "idea": "Test the known symmetric 2-(16,6,2), 2-(37,9,2), and 2-(56,11,2) designs for a signing that yields a nearly 3-gon with s=5, 8, or 10, respectively.",
    "why": "Quotienting by antipodes gives a symmetric 2-(1+k(k−1)/2,k,2) design, where k=s+1: each pair of quotient points shares two blocks, one accounting for each lift of the second point. Conversely, a two-sheeted incidence lift has no 4-cycle exactly when every quotient 4-cycle has odd sign parity.",
    "compute": "For each explicit design, assign one bit to each incidence and require the four bits on each 4-cycle to sum to 1 modulo 2. Solve by binary elimination without imposing any symmetry on the signs. For a solution, publish the blocks and signing, lift each incidence (p,L) to edges (p,t)–(L,t⊕bit), and report the exact order, degree, and girth, including a 6-cycle witness. For an inconsistent system, retain a subset of equations summing to 0=1; this rules out that design only."
  }
}
