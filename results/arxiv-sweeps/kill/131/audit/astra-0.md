{
  "faithful": true,
  "refutes_paper": true,
  "known": false,
  "plausible_witness": true,
  "verdict": "genuine",
  "paper_statement": "§5, “Discussion on the Threshold” (unnumbered): “We think that it may be possible to find a better encoding of the deck such that H(D) = o(nᵈ) even when kᵈ ≥ (1+ϵ) log nᵈ/H(π), which would prove non-identifiability of the lattice for a higher value (and disqualify kᵈ = log nᵈ/H(π) as a possibility for the true threshold).”",
  "reason": "The witness has d = 2 and a fixed positive non-uniform law π = (1/3, 2/3); it uses §1’s “i.i.d. vertex labels (also called colors) from a fixed π” and cards for which “the coloring and orientation are observed, but the location is not.” The m = ⌊n/k⌋² indicated windows are disjoint, so their ordered tuple X has entropy mk²H(π). Given D, each tuple entry has at most (n−k+1)² ≤ n² possible values, so H(X|D) ≤ m log(n²). Thus H(D) ≥ H(X) − H(X|D) ≥ m[k²H(π) − log(n²)] ≥ n²H(π)ϵ/[4(1+ϵ)], using the stated scale and k⌊n/k⌋ ≥ n/2. This rules out sublinear deck entropy for every fixed ϵ > 0, but does not establish identifiability. No such obstruction is recorded or cited in §5, which says “However, we do not rule out this possibility.”",
  "check_next": "Check the conditional count for each fixed deck: the ordered tuple need not be recoverable from the deck, but each entry must be one of its cards. The same count with ⌊n/k⌋ᵈ disjoint windows replaces 4 by 2ᵈ, so the obstruction does not depend on the particular dimension or color law chosen." 
}
