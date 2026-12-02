{
  "action": "team",
  "reason": "The sporadic exclusions cover individual stabilizers, not whole groups. A systematic table search can close that gap, while two small-field classical families admit exact fixed-point tests beyond the tabulated ranks.",
  "hypothesis": {
    "idea": "Test three sources of high fixed-point coverage: untested maximal stabilizers in tabulated simple groups; Sp(2n,2) on each type of quadratic form; and Ω(2n+1,3) on each type of nonsingular line.",
    "why": "Every element of Sp(2n,2) preserves a quadratic form, and every odd-dimensional special orthogonal element has eigenvalue 1. Neither fact guarantees a fixed point of a specified type, so the two transitive orbits must be counted separately.",
    "compute": "1. Sweep available tables of marks, coset characters, and verified maximal-subgroup fusions, starting with the remaining Tits-group actions. Sum exact class sizes meeting each stabilizer and flag coverage strictly above 236/325. 2. For H = O^±(2n,2), n ≥ 3, compute F(h) as the number of vectors v in Fix(h) with Q(v) = 0, including zero: these parametrize the fixed forms of the same type as Q. Apply the fixed-incidence formula by H-classes. 3. For Ω(2n+1,3), start at n = 3 and sum class sizes separately for each line type: a class fixes that type exactly when the quadratic form on its +1 or −1 eigenspace represents the required nonzero value. For any strict crossing, retain the group, orbit, zero-class sizes, and group order as the certificate."
  }
}
