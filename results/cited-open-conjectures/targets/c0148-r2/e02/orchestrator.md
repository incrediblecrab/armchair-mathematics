{
  "action": "team",
  "reason": "The size-eight boundary data favor positivity, but they say little about four-row nonhook targets. A principal-specialization zero gives a sharper search criterion there: one nonzero evaluation in the same number of variables would force a negative coefficient.",
  "hypothesis": {
    "idea": "Test four- and five-variable inputs at and immediately below the first row-length threshold where Macdonald's principal specialization vanishes. Independently close the untested size-eight degree gaps.",
    "why": "In m variables, J_μ(1,t,…,t^{m−1}) has a cell factor t^{i−1}−q^{j−1}t^m. At t=q^(−h) it vanishes when μ_i>h(m−i+1) for some i. For real q>1 every Schur function of length at most m is strictly positive on this alphabet. Thus Wilson positivity requires the entire m-variable specialization to vanish, not just this one evaluation.",
    "compute": "Team 1: take m=4,5 and h=1,2,3; enumerate by increasing size shapes crossing an interior threshold by one cell while staying within the other bounds. Evaluate the integral form exactly at q=2, t=2^(−h), x=(1,…,1), cancelling before specialization. A nonzero value is a lead: recover an explicit λ, degree and negative Laurent coefficient. Team 2: on the nonvanishing side μ_i=h(m−i+1), compute four- and five-row nonhook Schur coefficients by horizontal-strip branching and Vandermonde extraction. Team 3: reuse the two size-eight numerators; test the gaps via mixed forward differences in i=s−A−1 and j=h−s−1, including v=0, and cover small h directly. A negative difference alone is not a counterexample."
  }
}
