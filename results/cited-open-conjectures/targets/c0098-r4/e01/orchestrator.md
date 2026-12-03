{
  "action": "team",
  "reason": "The first possible failure is p=7: a nonplanar set contains an affine frame, whose six secants have distinct directions. Test small primes exhaustively while two independent searches probe larger primes.",
  "hypothesis": {
    "idea": "Search for a counterexample as a small configuration, a graph with multiplicative symmetry, or a nonplanar lift of a planar graph with few slopes.",
    "why": "The graph search has a rigorous basis: at most p projective direction points meet at most p(p+1) of the p²+p+1 projective lines. A missed line gives a linear coordinate that separates all p points, so any counterexample can be written as (x,f(x),g(x)).",
    "compute": "1. For p=7, then 11 and 13 as feasible, extend the frame {0,e1,e2,e3} by backtracking; prune whenever the direction count exceeds p. 2. Test graph pairs (f,g) that are linear on each multiplicative coset of an index-3 or index-4 subgroup, taking f(0)=g(0)=0. 3. Start with f(x)=x^((p+1)/2). Group unordered pairs by their f-secant slope, then search refinements into at most p blocks. Within each block impose equal g-secant slopes as linear equations over F_p. A kernel of dimension greater than three yields a g outside span{1,x,f}. For any hit, return the points, a nonzero affine-frame determinant modulo p, and the complete secant-direction set normalized by first nonzero coordinate."
  }
}
