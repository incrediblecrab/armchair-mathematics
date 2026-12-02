{
  "action": "extremes",
  "reason": "The searches leave two distinct regimes open: high rank with small irregular gaps, where the determinant has strong cancellation, and large shifts, where only edge coefficients were checked. The Schur reduction lets both searches fix the rows.",
  "hypothesis": {
    "idea": "Test whether opening a gap in an otherwise consecutive column list produces a negative interior coefficient.",
    "why": "A block of tightly spaced columns retains cancellation, while moving a second block changes the determinant in a way that a uniform shift does not. This family includes consecutive-column controls.",
    "compute": "Take I=(0,...,r-1) and j_q=s+q+d·1_{q>=m} for 0<=q<r. First test r=6,...,16, s=0, d in {1,2,4,8}, and every 1<=m<r. Then test r in {4,8,12}, s in {32,64}, m=floor(r/2), and d in {0,1,4,16}. Compute exact monomial coefficients through floor(S/2), S=sum(I)+sum(J), using reversal for the rest. Independently recompute any negative coefficient by exact determinant evaluation and interpolation, and report I,J,k and the signed integer."
  }
}
