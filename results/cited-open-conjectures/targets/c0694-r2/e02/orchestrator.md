{
  "action": "deepen",
  "reason": "At n=16, the one-sided AGL(4,2) search has 32,432,400 rows. A different left symmetry reduces it to exactly 4,332 rows without imposing the conjugation symmetry that ruled out the earlier construction.",
  "hypothesis": {
    "idea": "Test whether the even centers form a union of LgH, where H=AGL(4,2) on 16 points and L=PΓL(2,8)×C5 acts on disjoint blocks of 9 and 5 points, fixing the last 2.",
    "why": "Both groups are even. The only nonidentity cycle type they share is 2^4 1^8: an L-element with nontrivial C5 component has a power that is a single 5-cycle, impossible in H; otherwise it fixes at least seven points, and a nonidentity affine map fixing that many fixes a hyperplane pointwise and is an involution. There are 63 such involutions in L and 210 in H. Burnside therefore gives exactly 4,290·(1+63·210/(105·binom(16,8)))=4,332 double cosets per parity.",
    "compute": "Enumerate the double cosets. For each odd representative g and even double coset D, set M[g,D]=#{t in T : tg in D}, retaining multiplicities. Solve Mx=1 with binary x; discard any column containing an entry greater than one. If feasible, publish the selected representatives and verify all 4,332 integer row sums equal one. This certifies coverage of every odd permutation because the counts are constant on LgH; adjoining a right translate of the selected centers by (1 2) gives the full complement. Infeasibility rules out only this symmetry family."
  }
}
