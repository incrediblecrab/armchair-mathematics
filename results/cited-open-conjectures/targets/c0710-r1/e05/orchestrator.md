{
  "action": "synth",
  "reason": "The displayed mask survives the symmetric-quadruple test but already contradicts the published short-length result: its first 12 indices lie in [0,48], while Q(49)=11. Test the two obstructions together before attempting another rational-point search.",
  "hypothesis": {
    "idea": "Every 13-index subset of [0,56] either contains an excluded symmetric quadruple or exceeds a known square-count bound on a shorter arithmetic progression of indices.",
    "why": "On indices u,u+d,…,u+(L−1)d, the terms themselves form a progression with nonzero step dq. Thus the published bound Q(L) applies to dilated windows as well as consecutive ones, independently of the size of q.",
    "compute": "Encode 57 Boolean variables with exactly 13 selected. Forbid each certified excluded quadruple, and impose an at-most-Q(L) constraint on every contained index progression of length 6≤L≤52, using the published exact values. If unsatisfiable, produce a checkable UNSAT certificate, which would settle N=57. If satisfiable, return a surviving mask and its shortest five-index block for targeted common-slope analysis; the mask alone is not a counterexample."
  }
}
