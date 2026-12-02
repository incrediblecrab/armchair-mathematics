{
  "action": "deepen",
  "reason": "Test duals of punctured Segre grids. Each grid point lies on two intersecting ruling lines, while a third plane can meet both lines without containing either. This incidence pattern is absent from the disjoint-leg packing exclusion, and fields of order 5 and 7 lie outside the reported rank-4 projective search.",
  "hypothesis": {
    "idea": "Over F_p, represent a rank-4 primal N by columns (1,i,j,ij). On the grid, a plane with equation (i-a)(j-b)=0 contains a whole row and column, whereas the plane j=i contains the diagonal. Retaining or deleting their intersection points varies the line–plane incidences in N*'s primal without changing the ambient representation.",
    "why": "Deleting (a,a) simultaneously shortens a row, a column, and the diagonal plane section. Comparing this with deletion of an off-diagonal crossing tests the interaction rather than just increasing line sizes.",
    "compute": "For p=5,7 start with supports i∈R or j∈C, where R,C each have one or two elements. Adjoin the graph j=i or j=i+1, then delete subsets of the row–column crossings; prioritize supports of at most 20 points. Compute ranks modulo p and use the exact cyclic-restriction recurrence for H* of the dual. Count negative roots of Γ with multiplicity by squarefree factorization and Sturm sequences. For any deficit, record the support and independently recompute H* by Möbius inversion and kernel convolution on the dual flats."
  }
}
