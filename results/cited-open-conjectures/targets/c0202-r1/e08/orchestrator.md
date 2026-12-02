{
  "action": "deepen",
  "reason": "The periodic-gap argument gives exact cuts beyond the tested A/B family. At prime lengths, a failure across any such cut cannot be explained by the power exception.",
  "hypothesis": {
    "idea": "Test cuts anchored by arbitrary primitive first occurrences u=g(r) and v=g(r+1) of length p, with r≡1 mod 4. Prioritize roots with several tied longest zero runs: a competing rotation may constrain one endpoint but not its reflection when p does not divide n.",
    "why": "No infinite periodic minimum lies strictly between u∞ and v∞. A minimum x beginning with u has its p-shift at least x; prepending the odd-weight u reverses order, giving x≤u∞. Prepending the even-weight v preserves order, giving x≥v∞ for a minimum beginning with v. No other p-bit prefix fits between them. At prime n>p neither periodic endpoint is available, so the question is whether their nearest length-n replacements still reflect.",
    "compute": "Enumerate all such root pairs for p≤20 and test n=47,53,59 at C=(r+1)·2^(n−p). For each occupied split, use exact prefix feasibility to find the greatest left rank a and least right rank b; test b=2C−1−a. For any miss, retain the words, rotation ranks and an exact exclusion of every interior rank. Compute every relative Hamming distance to distinguish a graph counterexample from a displayed-word failure."
  }
}
