{
  "action": "deepen",
  "reason": "Rank 4 is the smallest rank where two unequal interior charges can be separated by a zero interior charge while both endpoints are positive. A diagonal transfer can test this regime several product periods past the existing degree-20 scan without counting any array twice.",
  "hypothesis": {
    "idea": "Test whether the spacing of unequal interior charges produces a coefficient mismatch. At rank 4 and levels 5 and 6, test every boundary with positive endpoints and at least two distinct positive interior charge values. This includes the separated (1,2,0,1,1), adjacent (1,2,1,0,1), and fully occupied (1,2,1,1,1) cases.",
    "why": "Sweep diagonals indexed by j=(i+c−1)/2. Both predecessors of a vertex in row c lie in row c−1, one on diagonal j and one on j−1. Thus one vector of maximum path sums suffices as the transfer state, and each sequence of frequency choices represents exactly one array.",
    "compute": "Compare every coefficient through N=4(2k+8). On each diagonal visit rows c=1,…,7 in order, with i=2j−c+1. Skip i<−1; fix boundary frequencies from the definition; choose nonnegative frequencies at 1≤i≤N; force zero above N. Update H_c(j)=f_i^(c)+max(H_{c−1}(j),H_{c−1}(j−1)), using zero for absent predecessors. Reject H_c(j)>k and add weight i f_i^(c) only for i>0. Merge equal states by adding their truncated counting polynomials. Expand the product independently, retaining repeated residues. If a coefficient differs, verify the first disputed weight by direct enumeration of parity-allowed arrays and a row-by-row path test."
  }
}
