{
  "action": "deepen",
  "reason": "No counterexample is known from the reported searches. The next four uncovered rows, n=8276–8279, admit an unrestricted test: a spaced order-four identity leaves at most ten unknown bits in the first central join.",
  "hypothesis": {
    "idea": "Test whether any nonconstant binary profile on these four rows survives all four difference equations, without assuming reflection symmetry or constant ends.",
    "why": "Write n=8276+h. Since 8276=4·2069, the order-8276 difference reduces modulo 2069 to coefficients (1,−4,6,−4,1) at spacing 2069. The two sides have common binary subset sums only 0 and 8, so all five bits agree. Thus F(4138+s)=F(s) for 0≤s≤h. The central window at prime 4133 is [4133,n−4133]: of its 11+h bits, 1+h are already fixed by the ends.",
    "compute": "Normalize F(0)=0 and retain every surviving end assignment through prime 8147. Enforce the quintuple equalities and, for n≥8278, the triples from 8278=2·4139. Test all four shifted order-(n−3) residues at 4133, then at 4129, 4127 and 4111; these last three steps expose 8, 4 and 32 further bits, so use a 16+16 join at 4111 for each parent assignment. Continue the prime sieve and exact central-block closure. Certify a counterexample only by outputting a full nonconstant profile and its four zero integer differences; if none survives, report only the finite exclusion."
  }
}
