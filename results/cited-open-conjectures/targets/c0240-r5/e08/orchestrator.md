{
  "action": "deepen",
  "reason": "Audit n=31, the first unresolved modulus. The prime two-star bound gives a new constraint on every surviving triple pin: each of its three shifts must occur as the sole pin witness of some family member. This can cut the candidate pool without guessing that member’s entire signature.",
  "hypothesis": {
    "idea": "Every B at n=31 satisfies the star bound. Test the triple-pin survivors by branching on omitted points rather than on a second minimum signature.",
    "why": "Write A_i=B+i and let R={a,b,c} be a member’s signature. In a strict counterexample, {b,c} cannot hit every signature. Hence some member contains A_a but omits a point x in A_b\\A_a and a point y in A_c\\A_a, possibly x=y. Every family member must therefore contain a translate avoiding {x,y}: its intersection with that particular member contains one. The same constraint holds independently for b and c.",
    "compute": "Enumerate affine representatives at 31 and apply binary/dual certificates and the existing tail filters first. For each surviving realizable triple R, branch successively on the three omitted-point pairs, merging branches with identical allowed shift sets. Count exactly the sets whose signature meets R, has size at least three, and meets each branch’s allowed shift set. A branch closes if this count is at most 2^(31-|B|). Apply the second-minimum-signature split to surviving branches; track r>=4 separately. Report unresolved representatives and pins explicitly rather than treating an oversized pool as a counterexample."
  }
}
