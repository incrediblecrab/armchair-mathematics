{
  "action": "extremes",
  "reason": "For fixed complement size d, one finite search can cover every cyclic order, not just n=31. Start with d=4: a counterexample needs 17 holes, but after translation all active points lie among at most 13 candidate positions.",
  "hypothesis": {
    "idea": "Test whether coincidences among differences of a four-point complement D allow more than 16 pairwise-compatible holes. If all types are eliminated, advance to d=5 with threshold 33.",
    "why": "Translate one active point to 0. Every other active point shares a witness with 0, so lies in D−D. Write D={a_i}. A witness for a nonempty hole has shift x−a_k with x in D−D. Two candidate shifts coincide exactly when two three-term sums of the a_i agree modulo n. These equalities therefore determine the entire point–witness incidence table.",
    "compute": "Normalize a_0=0 and represent a_i/n by distinct rationals in [0,1). Enumerate realizable equality patterns of three-term sums modulo 1 with exact linear arithmetic; the only possible integer offsets are −2 through 2. For each pattern, enumerate subholes of the candidate witnesses restricted to D−D and solve the exact weighted intersecting-mask problem, counting the empty hole once. On strict excess, clear denominators to recover n and D, then list the selected holes and verify every pairwise union against the actual translates."
  }
}
