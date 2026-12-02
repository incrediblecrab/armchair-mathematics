{
  "action": "deepen",
  "reason": "The ideal-count cap excluded every connected self-dual target at widths 14 and 16. A free-start lattice-path formula can bypass that cap and test shapes with several surviving diagonal cells, rather than extrapolating from small positive coefficients.",
  "hypothesis": {
    "idea": "Compute the filling polynomial by treating the diagonal entries as ordered path starts. Test connected intervals where the parts of λ complement those of μ in {1,…,N}, μ⊆λ, and the number of surviving diagonal cells is 4, 6, or 8. Start at N=14, then N=16.",
    "why": "At positive integer t, encode cell (i,j) by an east step ending at x=j−i at height i+entry. Vertex-disjointness enforces weak column increase. In an uncut row, omit the first east step: its height becomes a free start at x=0. This leaves an ordered sum of path determinants that can be evaluated as one Pfaffian.",
    "compute": "Put r=ℓ(λ), f=ℓ(μ). Use sinks (λ_j−1,t−1+j), fixed starts (μ_i−1,i) for i≤f, and r−f increasing free starts (0,u) with f+1≤u≤t−1+r. Let F and B be the fixed-start and free-start binomial path-count matrices, respectively (zero for negative displacement). Set M_ab=Σ_{u<v}(B_ua B_vb−B_ub B_va). For even r−f, test Ω(t)=(−1)^{f(f−1)/2} Pf([[0,F],[−Fᵀ,M]]). First compare against exact chain counts at widths ≤9, including mixed fixed/free starts. Then recover [t]Ω exactly: for m cells and longest chain of h cells, reciprocity gives zeros at 0,−1,…,1−h, so evaluations at 1,…,m−h+1 suffice. Independently verify any negative result by the strict-chain signed sum and save its endpoints and chain counts."
  }
}
