{
  "action": "team",
  "reason": "Singleton insertion preserves a stronger property that implies the conjecture: real stability of H. This identifies repeated-label insertions as the first possible obstruction and gives a targeted proof search alongside a direct counterexample search.",
  "hypothesis": {
    "idea": "Every reachable H(a,b,c) is real stable. If so, differentiating i times in a and specializing a=0, c=1 proves real-rootedness of every nonzero row.",
    "why": "Write S=∂a+∂b+∂c. For even N, B₁ sends H to H+2aSH; for odd N, it sends H to (b+c)H+2bcSH. Dividing by aH or bcH gives respectively 1/a+2SH/H or 1/b+1/c+2SH/H. Both have strictly negative imaginary part when all variables are in the upper half-plane and H is stable.",
    "compute": "1. Test the invariant on small ordered compositions using H(s+u,s+1,s). A rational u giving nonreal s-roots is an exact obstruction; testing all real u covers all lines parallel to (1,1,1) by translation, scaling and continuity. 2. Test whether B₂ preserves stability on each parity class, starting from the exact identity 2B₂=D²+E, where E=x(y²+z²)∂x+y(x²+z²)∂y+z(x²+y²)∂z. Distinguish an arbitrary stable input from a reachable prefix. 3. Independently search every row of every ordered composition through N=14, then full middle rows of irregular compositions at N=32,48,64. Prioritize extensions of any unstable prefix, but report a conjecture counterexample only with explicit multiplicities, i, exact P, and a whole-line Sturm count below the degree of its squarefree part."
  }
}
