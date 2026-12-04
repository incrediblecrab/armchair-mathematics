{
  "action": "swarm",
  "reason": "The conjectured values are already lower bounds: on the lines x=0 and x=1, take all points for even n or omit one point per line for odd n. An n-point zero sum would have to lie on one line; for even n its second-coordinate sum would be n/2, and for odd n neither line has n points. Thus a counterexample exists exactly when a zero-sum-free set reaches the claimed threshold.",
  "hypothesis": {
    "idea": "Search for threshold-size sets in parallel by exact small-n search, modifications of the two-line construction, and constructions using fibers of reduction modulo a proper divisor, especially for n=9 and 15.",
    "why": "The two-line obstruction misses the target by just one point. Composite moduli offer a different obstruction: a zero sum must first project to zero in the quotient, which restricts how many points it can take from each fiber.",
    "compute": "For small n, select exactly k points at the claimed threshold. Whenever a candidate contains an n-point zero sum, add a constraint forbidding selection of that entire n-subset and solve again. For every proposed witness A, report its coordinates and compute the exact integer count D[n,0] by initializing D[0,0]=1 and all other entries to zero, then for each a in A updating D[j,s] += D[j-1,s-a] in descending j. Only D[n,0]=0 certifies a witness."
  }
}
