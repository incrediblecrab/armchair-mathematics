{
  "action": "deepen",
  "reason": "Five disjoint pairs of equal parity force exact equations on the remaining 13 terms, even when those terms repeat parity sites. This tests a whole multiplicity regime without enumerating its lifts.",
  "hypothesis": {
    "idea": "In G=C₄³⊕C₂², no length-23 avoider has five disjoint pairs whose members agree modulo H=2G.",
    "why": "The five pair sums form a set P of five distinct elements of H=F₂³; a collision gives a four-sum, which already forces a twelve-sum. Write s=ΣP. Sums of two distinct members of P cover H except 0, since P intersects P+h for every nonzero h. By complementation, three-member sums cover H except s, and four-member sums form s+P. Thus every residual subset with parity sum zero and size 8, 6 or 4 must have actual sum 0, s or an element outside s+P, respectively. Otherwise whole pairs complete it to twelve terms.",
    "compute": "Normalize the three missing points of P to {0,e₁,e₂} by a global translation and a basis change. Enumerate residual 13-site parity multisets up to the remaining symmetries; discard those with four disjoint equal-parity pairs, since nine pairs overall force a pair-sum collision. Write each residual lift as a fixed representative plus three unknown bits. Eliminate the linear equations from all 6- and 8-rows first, then impose the 4-row constraints on survivors. For any surviving lift, restore the five pairs with their prescribed sums and compute the exact indexed N₁₂ on all 23 terms. Only N₁₂=0 certifies a counterexample."
  }
}
