[
  {
    "idea": "Search connected skew ribbons whose adjacent rows overlap in one column. An explicit seed is λ=(3,2,1), μ=(4,2,2), ν=(5,4,3,2): its base LR coefficient is 6−3·1=3 by the ribbon determinant and Pieri's rule.",
    "why": "Stretching makes every overlap M columns wide. In the skew Jacobi–Trudi determinant, each entry immediately below the diagonal changes from h₀=1 to h_{M−1}. Thus the ribbon formula that gives the base count cannot simply be reused after stretching.",
    "compute": "Take 4–6 rows of widths w_i in {2,3,4}. Set λ_r=0, λ_i=λ_{i+1}+w_{i+1}−1 and ν_i=λ_i+w_i. Screen all three-part μ of size Σw_i by the ribbon determinant. For hits equal to 3, count LR tableaux of shape Mν/Mλ and content Mμ at M=2,3,4, enforcing column strictness and the ballot condition on every reading-word prefix.",
    "progress_signal": "Return the widths, μ, M and exact counts if the stretched count is outside {5,6}, {7,10} or {9,15}, respectively. The seed checks the base-count implementation; it is not itself a claimed counterexample."
  },
  {
    "idea": "Look for three affinely independent integral LR tableaux whose triangle omits a fractional vertex of the real tableau polytope.",
    "why": "If the vertex v has denominator q, then qv is a valid integral tableau array outside the dilated triangle. The sums of q base arrays already give binom(q+2,2) distinct tableaux, so qv certifies a count strictly above both predictions.",
    "compute": "Sample 5,000 triples of rank n=5–7 with λ_n=μ_n=0, successive gaps in {0,1,2}, and ν=λ+μ−Σt_i(e_i−e_{i+1}) for t_i in {1,2,3,4}. Keep valid partitions with at least four parts in μ and a 2×2 square in ν/λ. Enumerate base LR tableaux, stopping at four. For three noncollinear hits, form the rational polytope in row-by-letter counts using the same semistandard and ballot inequalities. Use exact linear optimization to test the affine equations and three edge inequalities of their triangle.",
    "progress_signal": "For an exterior vertex of denominator q≤4, save the triple, the three base arrays and qv, then recount at M=q. Conversely, if the polytope equals the triangle, its three lattice points make it unimodular in its plane: that input satisfies the quadratic law at every scale."
  },
  {
    "idea": "Search nonrectangular Kostka coefficients whose base count is 3 but whose stretching polynomial has degree at least 3. The paper's rectangular theorem does not cover these shapes.",
    "why": "For ρ=(u^p,v^q,0^s), u>v>0, and sorted content a strictly dominated by ρ at every proper prefix, the weight is interior. The Gelfand–Tsetlin fiber then has dimension D=pq+ps+qs−(p+q+s−1), the degree of its stretching polynomial. A base count of 3 with D≥3 would force a failure.",
    "compute": "Enumerate positive p,q,s with p+q+s≤7, |ρ|≤20 and 3≤D≤5. For each positive sorted content of the same size satisfying strict dominance, count tableaux by adding horizontal strips of sizes a_i. For any base count of 3, repeat with Mρ and Ma for M=2 through 2D−2. Convert directly to an LR triple by setting λ_i=Σ_{j>i}a_j, ν_i=λ_i+a_i and μ=ρ: the disjoint skew rows give exactly the Kostka count by Pieri at every scale.",
    "progress_signal": "Report the explicit LR triple and the first M outside both predictions. The cutoff is sufficient: the degree-D polynomial agrees with each prediction at 0 and 1, so each can agree at at most D−2 further scales. If no base count is 3, report the minimum attained for each D as bounded evidence for the conjecture."
  }
]
