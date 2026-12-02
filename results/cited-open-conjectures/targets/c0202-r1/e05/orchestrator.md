{
  "action": "synth",
  "reason": "The scans at n=53 ruled out ranks near 232 cuts but never identified the consecutive pair crossing any cut. An exact prefix-feasibility test can find those pairs without scanning the gaps.",
  "hypothesis": {
    "idea": "Test whether an exceptional jump survives breaking its predecessor’s period. Insert either bit at every position of each of the 317 reported exceptional predecessors at n=52, canonicalize at n=53, and find each distinct word’s actual successor. Every resulting predecessor is nonconstant and primitive.",
    "why": "These candidates come from observed adjacency failures, not just from words that look periodic. Finding the actual successor avoids assuming that an insertion preserves the order of the original pair.",
    "compute": "For a rank prefix q of length L, set h=g(q) on L bits. Build a finite automaton forbidding h[1:j−1] followed by the complement of h[j] for each j with q[j]=1: these are exactly the first mismatches giving a smaller rank prefix. Some necklace minimum begins with q iff the automaton admits a closed 53-step walk whose first L labels spell h. Use this Boolean predicate for radix predecessor/successor queries, first at the 232 unresolved cuts, then after the insertion candidates. For any failure, provide both endpoint words, their minimum rotation ranks, and an infeasibility certificate for each prefix cylinder partitioning the open gap. Report displayed distance and minimum distance over all relative rotations separately; only the latter exceeding one refutes graph adjacency."
  }
}
