{
  "action": "deepen",
  "reason": "At modulus 256, a counterexample needs at least 8 or 9 distinct progression-free step sizes in its odd part simultaneously. Testing their compatibility is a stronger filter than enumerating omission gaps for one step.",
  "hypothesis": {
    "idea": "No odd mask J of the required size admits enough simultaneous steps k for which J contains no triple j,j+k,j+2k.",
    "why": "Work modulo 128 with o=|J| and e=161−o. The doubling bound gives at most 128−o odd indices in E, so E contains at least 33 even indices. Those indices have at least 66 distinct halves. Thus at least e−62 indices k satisfy k,2k∈E, and each forbids a progression in J by B₃(2k,2k,2j+1). Identifying k with −k leaves at least 8 distinct step classes for o=84,83 and 9 for o=82,81.",
    "compute": "For each o, use Boolean variables for J and for unsigned steps of orders 32, 64 or 128. Require |J|=o and the stated minimum number of active steps; for every active k and every j, impose J_j+J_{j+k}+J_{j+2k}≤2. Split by one active step normalized to 1, 2 or 4 under odd dilation. An infeasible relaxation rules out that case. For feasible cases, link the steps to E and enforce full cube-freeness without fixing the translation of J. Verify any size-161 witness by listing its residues and counting all ordered cube triples, including repetitions, exactly."
  }
}
