{
  "action": "team",
  "reason": "An exponent above the prediction needs only one intersection number as a witness. An exponent below it requires controlling every admissible intersection number, so the two failure modes merit separate searches.",
  "hypothesis": {
    "idea": "Test three possibilities in parallel: a small-genus deficit, an excess at a prime-power threshold, and an existing theorem that rules out either failure mode.",
    "why": "The dimension constraint gives an exhaustive finite search at fixed genus: the positive parts a_i−1 form a partition of 3g−3. For an excess, a targeted search can reach larger genera without enumerating all partitions.",
    "compute": "First, compute exact D_g in increasing genus by memoized DVV recursion over those partitions, taking the LCM of reduced denominators. Second, test g near p(p−1)/2 for p=5,7, where the predicted exponent first reaches p; prioritize tuples with repeated degrees and record any excess as an explicit tuple and reduced fraction. Third, check the source paper and later results for proved bounds or verified ranges, distinguishing an upper bound from proof of attainment."
  }
}
