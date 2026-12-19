[
  {
    "idea": "Test two nearly complete lobes joined through unequal ports. Start with disjoint cliques of orders k₁ and k₂. On side i add a independent port set of size aᵢ adjacent to exactly rᵢ clique vertices. Join the two port sets completely, with no other edges.",
    "why": "The paper’s near-tight dumbbell is the control a₁=a₂=1, rᵢ=kᵢ. Thinning a port’s internal neighborhood can reduce its weight in the lobe’s Perron vector, so the connection may depress λ₂ less. Widening the opposite port independently tests whether degree imbalance can lower R enough to cross the bound.",
    "compute": "Take k₁ in {16,64,256,1024}, k₂−k₁ in {−2,0,2}, aᵢ in {1,2,4}, and rᵢ in {1,⌊kᵢ/2⌋,kᵢ−1,kᵢ}. Split each clique into port neighbors and nonneighbors. The resulting integer quotient has order at most six; all omitted eigenvalues are −1 or 0. Compute R by edge-class counts.",
    "progress_signal": "Compare the exact gap R−1−λ₂ with the same-size symmetric control. A hit requires explicit parameters and a rational q with R−1<q and at least two quotient eigenvalues above q, certified by radical bounds and a Sturm count. A shrinking positive gap supports tightness, not falsity."
  },
  {
    "idea": "Search nonuniform independent-set blowups of 3-connected, non-bipartite eight-vertex cores. This targets graphs with no bridge and adjacency rank at most eight, rather than large nearly complete lobes.",
    "why": "False twins add zero eigenvalues. There is also an exact stopping rule: writing L=λ₁ and t=λ₂, a violation forces S=2m−L²−t²<2t+1 because m≤LR<L(t+1). The trace gives 4t²≤(rank(A)−2)S. At rank at most eight this implies t<(3+√15)/2, so R≥√(n−1) rules out every n>20.",
    "compute": "Start with the 32 eligible twin-free cores having the smallest base gaps. Replace vertex i by sᵢ independent twins, putting all edges between classes adjacent in the core. Enumerate 11≤Σsᵢ≤20 with at most two sᵢ>1. For core adjacency B, the nonzero spectrum comes from B·diag(s), the degrees are d=Bs, and R is the sum of sᵢsⱼ/√(dᵢdⱼ) over core edges ij.",
    "progress_signal": "First retain only blowups with S<2t+1 by exact root isolation. A survivor clears a necessary spectral hurdle; it counts only if the core, multiplicities and disjoint rational intervals certify R−1<t."
  },
  {
    "idea": "At fixed R, search for a larger λ₂ by rewiring twin-free graphs with exactly two degrees. Choose degree pairs (d,D)=(4,9), (9,16) or (16,25) so the decision threshold is rational.",
    "why": "If h edges join unlike degrees, then R=n/2−h(1/√d−1/√D)²/2. Thus h fixes the entire irregularity discount, but not where those edges lie. Concentrating them away from a sparse cut may raise λ₂ without giving back any of that discount.",
    "compute": "For n≤64, seed connected non-bipartite realizations and try degree-preserving two-edge switches that also preserve h. Skip R−1≥D. For each fixed set of counts write R−1=p/q with q>0; score promising rewirings by exact symmetric inertia of qA−pI. Budget one 300-second run per degree pair.",
    "progress_signal": "Two positive eigenvalues of qA−pI are necessary and sufficient, even if the matrix is singular. The edge list, degree-pair counts and a rational inertia factorization would be a complete certificate. Without such a hit, the reported evidence still favors the conjecture."
  }
]
