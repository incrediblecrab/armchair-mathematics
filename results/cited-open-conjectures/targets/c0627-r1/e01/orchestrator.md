{
  "action": "swarm",
  "reason": "The conjectured threshold is exactly one above the length of the standard obstruction: kq−1 zeros and q−1 copies of each basis vector. Start by testing perturbations of that obstruction alongside constructions that could fail for a different reason.",
  "hypothesis": {
    "idea": "Search three families in parallel: perturbations of the basis construction, affine supports with one or two independent relations, and direct sums of blocks with gaps in their attainable zero-sum lengths.",
    "why": "Prioritize k=r, but also test k>r. For fixed q and r, a counterexample at the least failing k>r must have every multiplicity below q: otherwise deleting q equal terms gives a counterexample at k−1. This gives a separate, bounded-multiplicity search rather than assuming failure must start at k=r.",
    "compute": "For each candidate S of length (k+r)q−r, set d=r(q−1) and σ=sum(S). A kq-term zero-sum exists exactly when the deleted d terms can sum to σ. Compute reachable (length,sum) pairs up to length d, starting at (0,0) and processing each indexed term once by skip/take updates. Report a counterexample only with q,r,k, explicit multiplicities, and an exact computation showing (d,σ) is absent."
  }
}
