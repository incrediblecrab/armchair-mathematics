{
  "action": "team",
  "reason": "Split the five remaining balanced cases at (k,n)=(3,12) by degree excess. An exact matching test handles all five; in the two zero-excess cases it reduces to testing whether a 7-by-7 graph has a perfect matching.",
  "hypothesis": {
    "idea": "Test whether one completion can make every heavy arc critical. Assign the (ℓ,h) pairs (4,10) and (5,11) to one worker, (3,10) and (4,11) to another, and (3,11) to the third. These groups have total excess above degree four of zero, one, and two on each high side, respectively.",
    "why": "In the diagonal-augmented matrix, fix a heavy entry e=(r,c) with row sum a and column sum b. A witness rectangle containing e must omit the other b−1 rows incident to c and the other a−1 columns incident to r. Delete all rows incident to c and all columns incident to r, and let ν be the residual matching number. By König’s theorem the maximum shore total is exactly 2+(12−b)+(12−a)−ν. Thus e has a witness exactly when ν≤16−a−b. For a=b=5 this says the residual 7-by-7 graph has no perfect matching.",
    "compute": "Enumerate the admissible forest and light-block classes with shared internal blocks P,Q and variable diagonal perfect matchings. When an arc fails the test, record its a+b−2 forced omissions and 17−a−b disjoint residual matching edges: those entries alone force 15 omissions, leaving shore total at most 9. Forbid that conjunction and continue. For any survivor, output the arc list and degree pairs, check strong connectivity after every deletion of at most two vertices, and give a separating deletion set for every arc. Report an exclusion only for classes fully exhausted."
  }
}
