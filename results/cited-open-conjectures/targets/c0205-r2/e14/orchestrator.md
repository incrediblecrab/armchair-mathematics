{
  "action": "synth",
  "reason": "No counterexample has been found, but five cases still separate the reported k=3 lower bound of 12 from 13. One matching-based obstruction works in all five and can rule out many completions at once.",
  "hypothesis": {
    "idea": "Test whether every strong completion in the five remaining cases has a removable heavy arc. Search one shared diagonal-augmented matrix, learning a clause from each removable arc rather than guessing a separator for every arc.",
    "why": "A critical heavy entry e must be the sole 1 in a rectangle whose row and column counts sum to 10. Its complement therefore contains 14 row or column copies and must cover every other 1. The r other neighbors of e's row and the c other neighbors of its column are forced into that cover. A matching of size 15−r−c outside those copies and e's endpoints forces a fifteenth copy. Thus e, the r+c star entries, and the matching form a 16-entry obstruction valid in every completion containing them. In the zero-excess cases this is exactly a perfect matching in the residual 7-by-7 matrix.",
    "compute": "Run lazy SAT for (ℓ,h)=(4,10),(5,11),(3,10),(4,11),(3,11), enforcing the margins and internal perfect matchings. For each empty rectangle with shore total 10 and both shores nonempty, require at least one entry. For each heavy e with a matching obstruction, forbid the conjunction of its 16 entries. If a matrix survives, reconstruct the digraph, list its degree pairs, check all 79 deletions of at most two vertices, and extract an endpoint-avoiding separator for every arc deletion. Raise the k=3 lower bound to 13 only if all five searches finish UNSAT."
  }
}
