{
  "action": "team",
  "reason": "Fi24′/Fi23 is an exact class-table calculation, not a reason to wait on the other families. Three independent tests can close that gap and probe actions the first round did not exclude.",
  "hypothesis": {
    "idea": "Test three candidates in parallel: table-listed maximal-subgroup actions starting with Fi24′/Fi23; Sp(2m,2) on quadratic forms of each sign for m ≥ 3; and PSL_n(q) on planes for odd q.",
    "why": "The first test can screen many stabilizers with one calculation. In the second, preserving a quadratic form is not enough: its sign must match the chosen orbit. In the third, odd q introduces a quadratic determinant character absent from the even-q bound.",
    "compute": "For the table sweep, sum 1/|C_G(g)| over classes where the coset permutation character vanishes, or over classes missed by a verified fusion. For Sp(2m,2), solve for each class representative’s invariant quadratic forms and record which Arf invariants occur. For the plane action, use the determinant-one cycle index, counting matrices with no irreducible quadratic factor and total linear-factor multiplicity at most one. For any candidate, give G, H, and an exact derangement count D satisfying 325D < 89|G|."
  }
}
