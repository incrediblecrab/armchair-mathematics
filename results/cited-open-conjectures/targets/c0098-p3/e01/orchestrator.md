{
  "action": "swarm",
  "reason": "A putative counterexample has an exact graph representation. This gives a common test for structured families and an independent route to exhaustive small-prime searches.",
  "hypothesis": {
    "idea": "Search for two functions f,g on F_p such that 1,t,f,g are linearly independent but their joint secant slopes take at most p values. Prioritize piecewise-affine functions on multiplicative cosets.",
    "why": "At most p directions meet at most p(p+1) lines in the projective plane of directions, which has p²+p+1 lines. A missed line therefore exists. Using its corresponding two-dimensional subspace as the kernel of the first coordinate makes the p points a graph (t,f(t),g(t)). Linear independence is then exactly nonplanarity.",
    "compute": "For each candidate, compute the rank over F_p of the rows (1,t,f(t),g(t)) and the exact set of pairs ((f(t+h)-f(t))/h,(g(t+h)-g(t))/h) for all t and nonzero h. Independently search small primes starting at p=7 by fixing an affine tetrahedron to 0,e1,e2,e3 and pruning as soon as the direction count exceeds p. The tetrahedron alone rules out p=5 with six directions."
  }
}
