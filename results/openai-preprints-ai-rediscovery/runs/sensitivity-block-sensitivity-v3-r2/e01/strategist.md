[
  {
    "idea": "Reduce ¬P to a single finite witness by composition. Search even for a fractional block packing: m sensitive block occurrences at one input, with each coordinate used at most d times, such that m > d·s(f)².",
    "why": "Translate the witness input to zero and complement the output so f(0)=0. Compose f with disjoint copies of a normalized inner function h having t disjoint witnesses at zero. Each batch of d inner witnesses per coordinate lifts all m outer occurrences, giving at least m⌊t/d⌋ disjoint blocks, while sensitivity grows by at most s(f).",
    "compute": "Formalize the lifting lemma first for d=1, then test repeated coordinate use with the three sensitive pairs of majority-of-three at zero and parity on two bits as the inner function. Screen small truth tables using rational fractional-packing LPs; clear denominators of any winning witness.",
    "progress_signal": "The d=1 lemma already shows P is equivalent to the bound with C=1. For general d, choose s(f)² < q < m/d and seed with parity on T bits, where m⌊t/d⌋ ≥ qt for all t ≥ T. Iteration then makes bs/s² unbounded."
  },
  {
    "idea": "Give the finite search an exact dimension cutoff: existence of any f with s(f) ≤ k and bs(f) ≥ m is equivalent to a Boolean labeling problem on exactly m rows of k bits.",
    "why": "Shrink m disjoint witnesses to inclusion-minimal blocks. At each flipped endpoint, undoing any bit of its block changes the output, so its width is at most k. Freeze unused coordinates, normalize the base to zero, and pad each row with dummy bits. Conversely, oppositely labeled full-row endpoints certify m disjoint witnesses.",
    "compute": "Encode one Boolean per cube vertex. Fix the origin to false and each vertex with exactly one full row and all other rows empty to true. Require at most k disagreeing neighbors per vertex. Do not impose row symmetry or minimality on padded rows. Start with (k,m)=(2,3), then target (2,5), which has only 1024 vertices.",
    "progress_signal": "A model at (2,5) supplies a finite witness for amplification. A Lean-replayed UNSAT certificate instead proves bs(f) ≤ 4 for every function of sensitivity at most two, regardless of dimension."
  },
  {
    "idea": "Seek a positive proof by charging conflicts between certificates, rather than bounding the size of every certificate.",
    "why": "At a normalized zero input with m disjoint sensitive blocks Bᵢ, choose a 1-certificate at each endpoint. Join i and j if either certificate fixes a bit of the other's block to zero. For an independent set J, take an inclusion-maximal zero input supported on the union of its blocks. It must omit a bit of every Bⱼ in J, since completing that block satisfies its certificate. Every omitted bit is sensitive by maximality.",
    "compute": "Prove the independent-set lemma in Lean. Writing s₀ for maximum sensitivity at a zero input and e for the number of conflict edges, the independent-set bound gives m² ≤ s₀(m+2e). Test the remaining sparsity target on small tables by minimizing, at each endpoint, the number of other blocks its certificate touches.",
    "progress_signal": "Choosing certificates with e = O(m·s(f)) would prove P. A checkable first case is s₀=1: two 1-neighbors force the fourth corner of their square to be 1, so each connected 1-component is a subcube. Its defining certificate has at most s(f) fixed bits, giving e ≤ m·s(f) in this case."
  }
]
