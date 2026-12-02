{
  "action": "team",
  "reason": "A counterexample can be certified without symbolic elimination: if an operator matrix has exact rank r at q=0, one (r+1)-minor nonzero at q=1 proves a rank increase for formal q. The search should target multiro w cases and exploit blocks that are small enough to certify exactly.",
  "hypothesis": {
    "idea": "Test three candidates in parallel: mixed column residues for m>1, multilinear row degrees for m=1, and classical harmonics obstructed at first order in q.",
    "why": "Every operator preserves each column's total degree modulo m. A rank increase in one residue block suffices because no other block can lose rank at formal q. In multilinear degrees, monomials are just assignments of labelled rows to columns, giving a separate inexpensive search.",
    "compute": "1. For n=2,3, m=2,3 and two rows, enumerate mixed-residue blocks in increasing total degree. 2. For m=1, n=3,4 and row degree (1,...,1), test 3 through 7 rows. In both searches stack all D_{q,d} of positive admissible order fitting the row degree; compare ranks at 0 and 1, using modular arithmetic to screen. 3. In two-row m=1 blocks for n=3,4, write the stack as A0+qA1 and test whether A1 maps any vector in ker A0 outside im A0, which obstructs a formal lift. For any hit, retain the parameters, an exact rational rank certificate at zero, and a larger minor nonzero at an integer specialization (modulo a prime suffices for that minor)."
  }
}
