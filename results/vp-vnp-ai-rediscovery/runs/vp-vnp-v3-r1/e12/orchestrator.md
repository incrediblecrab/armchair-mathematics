{
  "action": "deepen",
  "reason": "Test whether collapse ascends along every field extension, not just finite ones. The obstacle is that replacing circuit constants by variables can cause exponential degree growth. Homogeneous truncation gives a way to control that growth without invoking the unverified universal template.",
  "direction": "notP",
  "hypothesis": {
    "idea": "Prove `VP K = VNP K → VP L = VNP L` for any field extension L/K. In an L-verifier of size s and degree d, give each gate a fresh parameter for its constant term. Over K, compute only components of degrees 1 through d in the original variables, counting both input and witness variables but not parameters.",
    "why": "At gate t, the degree-j component should have parameter degree at most j(t+1): positive-degree factors split j between them, while a constant factor costs one parameter. The resulting verifier thus has polynomial total degree. Collapse over K computes its Boolean sum with the parameters left free; specializing them to the actual gate constants in L recovers the desired output.",
    "compute": "First prove the degree bound and specialization identity together by tape induction, including repeated operands and degree-zero outputs. Then assemble the O(s(d+1)²)-gate verifier family and check that specialization commutes with the Boolean sum. Compile and axiom-audit the ascent theorem independently of the universal template."
  }
}
