{
  "action": "team",
  "reason": "The two ways to falsify the formula need different certificates: one correlator suffices if the exponent is too large, but an exponent that is too small requires controlling every correlator at that genus.",
  "hypothesis": {
    "idea": "Test three possibilities in parallel: a small-genus deficit, an excess where the predicted exponent first reaches p, and a known theorem that rules out either direction.",
    "why": "The dimension condition gives ∑(a_i−1)=3g−3, so partitions of 3g−3 exhaust the nonzero correlators exactly. The first pairs with floor(2g/(p−1))=p are (g,p)=(10,5) and (21,7); these are useful stress tests for extra factorial divisibility, not assumed failure points.",
    "compute": "First, use memoized exact DVV recursion with string and dilaton reduction to compute the denominator LCM for g=2 through 10, retaining a maximizing partition for each prime. Second, at (10,5) and (21,7), test repeated-exponent partitions, starting with ⟨τ₂^(3g−3)⟩; verify any excess by an independent recurrence. Third, check the source paper and later results for proved bounds, verifying that their denominator invariant is the same D_g."
  }
}
