{
  "action": "deepen",
  "reason": "At N=57, every candidate set of 13 square indices contains a symmetric quadruple {u,u+h,u+k,u+h+k}. Without one, a repeated positive difference can occur only twice, in a three-term progression, and two such progressions cannot share a midpoint. That allows at most 56+13=69 differences counted with multiplicity, but 13 indices give 78.",
  "hypothesis": {
    "idea": "Every 13-index candidate contains a symmetric quadruple whose rational square progressions can be fully enumerated and none of which extends to 13 squares in that window.",
    "why": "Each quadruple shape gives a genus-one curve with a known rational point. A certified rank-zero result reduces the shape to an exact torsion computation, with no bound on the step or slope denominator.",
    "compute": "Enumerate coprime shapes 0<h<k with h+k≤56. For each certified rank-zero curve, enumerate all rational points up to projective scaling and discard constant progressions. For every translated and dilated copy in indices 0 through 56, test each resulting progression at all 57 indices by exact rational-square tests. Verify any win with the gcd-span certificate. Otherwise forbid that copy and use a proof-producing SAT solver to ask whether 13 indices can avoid all forbidden copies. Keep uncertified shapes unrestricted: UNSAT excludes N=57 exactly; a surviving mask identifies specific shapes for further descent, not a counterexample."
  }
}
