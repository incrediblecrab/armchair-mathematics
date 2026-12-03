{
  "action": "deepen",
  "reason": "At slack nine, only ten trace types have quartic weight. Splitting on those types gives a finite exact search for a counterexample without enumerating every maximal clique.",
  "hypothesis": {
    "idea": "The only types with a+b=4 are T(r,e)=(r,[2r+e],4-r), where e=0 or 1: the self-witness must be at j=2r or 2r+1 and forces the trace to equal [j]. Two distinct such types are compatible only at the same r, or as T(r,1), T(r+1,0). Thus a counterexample should be sought among cliques containing at most one quartic type.",
    "why": "The same-r pair confines the clique to the radius-r product. For the adjacent pair put s=4-r. Every member omits at most r+1 points from the first p+2r+2 and includes at most s points from the last q+2s; these blocks overlap in one point. With x=p+2r+1 and y=q+2s-1, the container count is L(x,r)L(y,s)+L(x,r+1)L(y,s-1). Compare it to product r when s(p-1)≤(r+1)(q+1), and to product r+1 otherwise, using (m-2k)L(m,k)≤m·binom(m-1,k) by telescoping.",
    "compute": "For the zero- and single-quartic branches, the quartic contribution is at most B/2. Sum the weights of all surviving lower-degree types at p=q to obtain a cubic upper bound U(q), valid for every p≤q. Discard every q with U(q)≤L(q+8,4), since that is at most B/2. On the finite remainder, restrict each single-type branch to its neighbors and run exact weighted-clique search, starting near q=4p and 2q=3p. For any strict win, output the trace list, verify every prefix-test pair including self-pairs, and compare its integer weight to all five product counts."
  }
}
