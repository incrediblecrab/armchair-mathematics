{
  "action": "deepen",
  "reason": "A deletion census of PG(4,2) tests every simple binary matroid of rank at most five, not just restrictions retaining a full hyperplane. The same census tests their duals through rank 26 without enumerating a high-rank flat lattice for each dual.",
  "hypothesis": {
    "idea": "Search every spanning restriction of PG(4,2) and its dual for nonreal zeros, including restrictions with irregular deletions on both sides of a hyperplane.",
    "why": "The dual search is feasible because flats of N* are complements of coloopless restrictions T of N, and the upper interval at such a flat is L(T*). A single deletion table therefore supplies the interval multiplicities for every dual computation.",
    "compute": "Start with the 31 nonzero binary five-vectors and delete one point at a time, retaining deletion multiplicities and deduplicating under GL(5,2). Check that orbit sizes at each size n sum to binom(31,n). Compute primal H* by QH*=C on flats. For the duals let a(N,T) count subsets restricting to T; obtain it by summing a(N\\e,T) over e and dividing by |N|−|T| for smaller T, with a(T,T)=1. Put d(N)=|N|−rk(N) and h_empty=1. For nonempty coloopless N compute h_N=H*_{N*}=(-x)^d(N)−Σ_T a(N,T) Q_{d(N)−d(T)} h_T, summing over proper coloopless restriction types including the empty one, with Q_g=(-1)^g(1+x+⋯+x^g). Primal coloops become dual loops and can be deleted for the dual calculation. Use exact square-free factorization and Sturm counts on Γ so repeated roots are not mistaken for failure. For any failure, give the retained binary columns, specify which side fails, and independently recompute the polynomial from its flat lattice before reporting the certificate."
  }
}
