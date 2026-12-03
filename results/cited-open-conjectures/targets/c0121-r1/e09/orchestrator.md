{
  "action": "deepen",
  "reason": "The branched A6 seed has an explicit obstruction to the directed-path proof: three compatible factors give a subtotal with E-row (1,0,1). The full row is (2,12,6), not a counterexample. This identifies exactly which omitted terms repair the midpoint and gives a focused test of whether that repair persists at unequal powers.",
  "hypothesis": {
    "idea": "In the seed (A,B,C,D,E,F)=(02,24,46,06,04,68), test E=04 rows of arbitrary monomials in the target triangulation (15,57,17,07,13,35). Start with independent powers of the first four factors; the last two allow all three turns at the second branching triangle as well.",
    "why": "After clearing monomial denominators, the numerators for (15,57,17,07) are AC+(B+E)(E+D), F(E+D)+C(1+D), AFE+(1+D)(AC+D(B+E)), and 1+D. At powers (1,1,1,2), extract the coefficient of A B C D² F, leaving E free. The subproduct (AC+BE)(FD+C)(DB+AFE)(1+D)² gives exactly 1+E², whereas the full product gives 2+12E+6E². Thus the obstruction occurs in a specified fiber, and its repair can be measured by exact coefficient extraction.",
    "compute": "Use the factored numerators to extract fixed A,B,C,F exponents first, then compare complete E-rows at each D exponent. Vary the powers independently and scan neighboring fibers, not just dilations of the displayed one. Prioritize fibers where the obstructing term choices reach both neighbors and the full midpoint ratio is smallest. Verify any deficit or valley by independent Ptolemy extraction, restoring the Laurent denominator shift and reporting the same monomial in its containing seed."
  }
}
