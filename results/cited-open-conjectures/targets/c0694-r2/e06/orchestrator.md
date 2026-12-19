{
  "action": "deepen",
  "reason": "The two pinned branches at n=16 are separately feasible, but their witnesses need not describe the same complement. Test a constraint neither branch tested: the frequency of a triple of actual centers must agree when counted from any of its three centers.",
  "hypothesis": {
    "idea": "Seek an exact three-center obstruction at n=16, using all odd targets at transposition distance three from the identity. This includes the six marked 4-cycles without assuming that any 5-cycle count vanishes.",
    "why": "Randomly conjugate a hypothetical even complement and right-translate it by a uniform even permutation; call the result C. Conditional on 1∈C, write q(u)=Pr(u∈C) and X(u,v)=Pr(u,v∈C). Right-translation invariance gives X(u,v)=X(u⁻¹,vu⁻¹) by rerooting at u. Exact coverage also gives ∑_{t∈T}X(u,tγ)=q(u) for every odd γ. Thus the same triple frequencies must satisfy the coverage equations at different roots, not merely fit each pin separately.",
    "compute": "Index u,v by even permutations of transposition distance at most four, compressing pairs by simultaneous S₁₆-conjugacy. Impose q(1)=1, X(1,u)=X(u,u)=q(u), symmetry, nonnegativity, and X(u,v)=0 whenever two distinct members of {1,u,v} have forbidden difference. Impose every rerooting equality whose indices are retained and every coverage row for γ of type (4), (3,2), or (2,2,2); all tγ are retained. Solve the rational LP first. If feasible, also require the principal moment matrix (X(u,v)) for u,v in a fixed A₆ to be positive semidefinite. Verify any infeasibility certificate exactly; a feasible moment table is not a tiling."
  }
}
