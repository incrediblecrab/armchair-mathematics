{
  "action": "deepen",
  "reason": "Affine G₂ has exact two-detector examples, but the tail certificate controls only colengths five and six. An exact Bruhat-order test for this type can search all colengths and trims at once, without assuming the affine C₂ folding formula extends.",
  "hypothesis": {
    "idea": "Test whether every zero-defect source below a positive in affine G₂ has a positive upward reflection neighbor. It suffices to take J empty.",
    "why": "Write w=t_{gλ}v with g,v in finite G₂ and λ dominant. Let ρ be the sum of the fundamental coweights on the support of λ. Then w=t_{g(λ−ρ)}(t_{gρ}v) is length-additive by the affine length formula: each nonzero root pairing at gρ already has its final sign and magnitude at least one. Thus a reduced word for every top consists of at most two repeated fundamental-translation blocks followed by one of finitely many fixed suffixes.",
    "compute": "For each template, read arbitrary subwords with a 12-state automaton tracking the finite Weyl part; label transitions by coroot displacement and count completed blocks. Its Parikh image gives an exact Presburger predicate B(y,w) for y≤w by the subword criterion. For each of the six positive roots α, count integers k satisfying B(s_{α,k}y,w) by splitting the finite one-dimensional fiber into disjoint intervals and residue classes. Their sum is d_w(y). Check against the length-20 two-detector control, then decide whether x≤z≤w can have q_w(x)=0<q_w(z) with no positive upward reflection image of x. For any solution, independently enumerate its interval and report reduced words and all neighbor degrees."
  }
}
