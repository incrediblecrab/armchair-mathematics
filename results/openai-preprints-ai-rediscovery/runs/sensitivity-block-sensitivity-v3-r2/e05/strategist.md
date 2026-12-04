[
  {
    "idea": "Prove P by finding a counting inequality on overlapping stars and squares of the canonical cube.",
    "why": "Randomly permute the m rows and the k coordinates within each row. This preserves the witness without assuming its labeling is symmetric. Each star then has a distribution supported on labelings with at most k crossings, and the four stars around each square must induce compatible marginals on that square. These constraints couple different coordinate directions at the same input, unlike separate sweep-density bounds.",
    "compute": "Build an orbit-reduced rational LP for star and square distributions, fixing zero to false and each full-row flip to true. Use (k,m)=(2,3) as a feasible control and (2,5) to test whether the relaxation detects a known obstruction. Then try (3,10), which has only 286 center orbits; add joint distributions on adjacent stars if needed.",
    "progress_signal": "An exact infeasibility certificate gives a finite counting proof whose coefficients can be tested for a formula at m=k²+1. A feasible rational solution instead identifies precisely which local consistency conditions still admit a pseudowitness."
  },
  {
    "idea": "Construct a counterexample of the form f(x)=g(Hx) over the binary field, searching for the linear map and the syndrome labeling together.",
    "why": "A rank-r construction needs only 2^r output labels. Kernel translations compress the cube without requiring interchangeable rows, cubical fibers, or a common accepting syndrome. Both the sensitivity cap and a disjoint-block witness can be encoded exactly on this quotient.",
    "compute": "Set g(0)=0. For every set T of one to three distinct nonzero r-bit columns, let p_T count private blocks of that type. Require Σp_T=10 and g(XOR T)=1 whenever p_T>0. Put c_h=Σ_{T containing h}p_T and impose Σ_h c_h[g(z)≠g(z+h)]≤3 at every syndrome z. Build H by giving each block occurrence fresh coordinates. Test the encoding at cap 2 with three blocks, then run ranks 4 and 5 at cap 3.",
    "progress_signal": "A model gives ten explicit disjoint sensitive blocks and at most 32 syndrome rows to verify before applying the compiled unit-bound reduction to prove not-P. An UNSAT certificate excludes that rank: zero columns and equal-column pairs can always be deleted from a minimal block."
  },
  {
    "idea": "Prove the quadratic bound for all functions of binary algebraic degree at most three, and extract a degree cutoff for future searches.",
    "why": "Restrict to the union of m disjoint minimal blocks at a witness of sensitivity cap k. All N retained coordinates are relevant, and at most k blocks are singletons, so 2m−k≤N. If the algebraic degree is d≥1, each relevant binary derivative is nonzero on at least a 2^(1−d) fraction of inputs. Averaging sensitivity gives N≤2^(d−1)k. For cubics this already proves m≤k² whenever k≥3.",
    "compute": "Formalize the derivative support bound by fixing variables outside a highest-degree monomial. For k=2, a cubic violation forces m=5, N=8, and sensitivity exactly two everywhere. The sign function is then a cube-adjacency eigenfunction supported on Walsh level two. Every relevant real cofactor difference is therefore nonzero affine and has support at least one half, forcing average sensitivity at least four. For k=1, square parity propagates any crossing edge to every parallel edge.",
    "progress_signal": "A Lean theorem for the cubic case and the general necessary inequality 2k²+2−k≤2^(d−1)k for a counterexample. In particular, a cap-three search can discard every construction of algebraic degree below four, independently of symmetry."
  }
]
