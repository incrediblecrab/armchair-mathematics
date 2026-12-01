{
  "faithful": true,
  "refutes_paper": true,
  "known": false,
  "plausible_witness": true,
  "verdict": "genuine",
  "paper_statement": "§5, “Discussion on the Threshold” (unnumbered): “We think that it may be possible to find a better encoding of the deck such that H(D) = o(n^d) even when k^d ≥ (1+ϵ) log(n^d)/H(π), which would prove non-identifiability of the lattice for a higher value (and disqualify k^d = log(n^d)/H(π) as a possibility for the true threshold).”",
  "reason": "The extraction asks whether the quoted §5 encoding is possible, not whether the lattice is identifiable. The witness has d=2 and a positive non-uniform probability vector π=(1/3,2/3), with §1’s “i.i.d. vertex labels (also called colors) from a fixed π” and cards for which “the coloring and orientation are observed, but the location is not.” The m=⌊n/k⌋² disjoint windows form an ordered tuple X with H(X)=mk²H(π); given D, each entry has at most (n−k+1)²≤n² possible values, so H(X|D)≤m log(n²). Thus H(D)≥H(X)−H(X|D)≥m(k²H(π)−log(n²)); the assumed scale and ⌊n/k⌋≥n/(2k) give H(D)/n²≥ϵH(π)/(4(1+ϵ)) for every fixed ϵ>0 and every admissible k. This excludes every proposed sequence, and the same count gives 1/2^d in place of 1/4 for any fixed d, without settling identifiability. Lemma 3.9 uses “non-overlapping regions of k^d vertices,” but no such entropy lower bound is reported or cited for this case; §5 says, “However, we do not rule out this possibility.”",
  "check_next": "Check the conditional-support step on a fixed deck: even with repeated cards, there are at most ((n−k+1)²)^m possible ordered tuples X. The deck need not reveal which cards came from the disjoint windows."
}
