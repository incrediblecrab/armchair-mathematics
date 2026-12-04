{
  "action": "deepen",
  "reason": "At 8256–8261, the four required difference orders start just above 8192. Reduction modulo 4 links each surviving endpoint assignment directly to the midpoint; modulo 8 also reaches the quarter points. These constraints can be added to the successful unfolded joins before branching.",
  "hypothesis": {
    "idea": "The dyadic constraints, combined with the prime endpoint and thirds joins, force a constant central block in each of the six dimensions.",
    "why": "Write E for the shift and s=n−3−8192. Modulo 4, (E−1)^8192 ≡ 1−2E^4096+E^8192. Thus fixed ends determine the parity of (E−1)^s F(t+4096) for t=0,1,2,3. Modulo 8, only shifts divisible by 2048 survive in the same expansion.",
    "compute": "For n=8256 through 8261, join the four exact difference rows reduced modulo 4 and 8 with the prime constraints on F before folding. Record which central layers are forced within each assignment. Where a constant block follows, exhaust both reflection branches by dominance and integer branching; report any unfinished branches as unresolved. Accept a counterexample only with a full nonconstant binary profile and four exact integer moment zeros."
  }
}
