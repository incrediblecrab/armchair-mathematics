{
  "action": "team",
  "reason": "A full enumeration above n=37 is expensive, but consecutiveness can be certified locally: only ranks strictly between two proposed endpoints need to be ruled out.",
  "hypothesis": {
    "idea": "Search for a rotation-class adjacency failure near a highly periodic word or a boundary between Gray-rank blocks. Prioritize primitive predecessors at n=64 to avoid ambiguity about the odd-prime-power exception.",
    "why": "A change in the minimizing rotation can make consecutive first-occurrence words look far apart without violating the conjecture. The decisive statistic is the minimum Hamming distance over all relative rotations, not the distance between the printed words.",
    "compute": "Run three tests in parallel: (1) scan complete rank windows straddling multiples of powers of two at n=38, 40, and 64; (2) at n=64, seed scans from the minimum-rank rotations of one- and two-bit perturbations of repeated short blocks; (3) use a SAT search for two canonical endpoints at a bounded rank gap, requiring every interior rank to have a strictly smaller-ranked rotation. For any hit, report both words and ranks, certify that both ranks are rotation minima, give a lowering rotation for every interior rank, and compute min_k wt(x XOR rho^k(y)). Only a minimum greater than one counts."
  }
}
