{
  "action": "deepen",
  "reason": "The last exclusion covers nested rank caps. A transversal matroid can impose three crossing caps while retaining an exact computation that does not enumerate labeled flats.",
  "hypothesis": {
    "idea": "Use nine matching slots in blocks A, B, C of sizes 2, 3, 4. For each J in {A,B,C,AB,BC,CA}, introduce n_J elements adjacent to every slot in J. The AB and BC restrictions share the B elements but have different rank caps, 5 and 7. Vary the shared class independently to test whether these competing constraints cause two gamma roots to collide.",
    "why": "Unlike nested truncations, increasing n_B changes the dependencies inside both capped restrictions without changing the multiplicities exclusive to either. Taking n_A≥2, n_B≥3, n_C≥4 keeps the total rank exactly nine throughout.",
    "compute": "Write c(S) for the slot count in block union S. By the matching min-cut formula, a count vector k has rank min_S(c(S)+Σ_{J⊈S}k_J). It represents a flat exactly when adding one element of each nonfull class separately raises rank. Above a fixed flat k, the number of flats of type l≥k is ∏_J binom(n_J−k_J,l_J−k_J), so compute KH*=T downward from the top. Start with n_A,n_C independently at capacity or ten times capacity and each pair-class size independently in {1,c(J),10c(J)}. For each profile sweep n_B=t≥3: partial B counts in a flat are at most two, so the recurrence is polynomial in t. Isolate real zeros of the gamma quartic’s discriminant, leading coefficient and constant term; test an integer in each admissible interval and every integral boundary separately. Report a counterexample only with its six multiplicities, exact H*, and a square-free Sturm count proving a root deficit."
  }
}
