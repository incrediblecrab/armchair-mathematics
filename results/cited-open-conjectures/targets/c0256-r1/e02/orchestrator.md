{
  "action": "deepen",
  "reason": "Modulus 128 is the smallest unresolved case. The forced pair (x,2x) makes exhaustive enumeration of the odd part practical without assuming sign symmetry or antipodal coverage.",
  "hypothesis": {
    "idea": "Test whether any admissible odd part at modulus 128 extends to an 81-element cube-free set.",
    "why": "Normalize x to 2 or 4 by odd dilation. On each odd x-cycle the gaps between omissions are 1, 2, or 3. A cycle of length L with h omissions has total gap deficit 3h−L; across all cycles this is only 5 for 41 selected odds and 2 for 42. This gives a short, exhaustive enumeration.",
    "compute": "Enumerate all such gap patterns with every phase. Write J={j:2j+1∈A} and E={k:2k∈A} modulo 64. Require x/2,x∈E, 0∉E and |E|=81−|J|. For each k form H_k=J∩(J−k). Exclude k if |H_k|>32; whenever b∈H_k−H_k, forbid simultaneous membership of k,b,k+b in E, since these complete a cube with one odd generator. Solve the remaining cardinality problem, cutting off each candidate containing a cube by forbidding its selected even indices from occurring together for this fixed J. For a survivor, print A and independently count ordered triples in A³ whose three pair sums and total belong to A, including repetitions. If every branch is exhausted, report the exclusion at 128, not a proof for larger moduli."
  }
}
