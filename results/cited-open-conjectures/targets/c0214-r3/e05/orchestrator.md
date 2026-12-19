{
  "action": "synth",
  "reason": "The width-10 exhaustive check and the unbounded-arm search can use the same calculation. Splitting the zeta matrix at the top-right cell gives an exact recurrence for the entire arm kernel without enumerating marked fillings.",
  "hypothesis": {
    "idea": "A core of width greater than 7 may have an arm kernel H(u) that is negative on a narrow interior interval even though its integral, the core’s linear coefficient, is positive. Search the kernel itself rather than a grid of arm lengths.",
    "why": "For x=(1,b), split the width-b zeta matrix as Z=[[A,B],[0,D]] according to whether the ideal contains x. The marked polynomial g(s) from the arm certificate is the corresponding entry of A^s B D^(-s-1): the middle step introduces x. Summing the formula for A_r gives H(u)=Σ_k(-u)^k Δ^k g(0). Thus the matrix K of kernels satisfies u A K+(1-u)K D=B, by the finite geometric-series identity applied to T(X)=A X D^(-1). Both diagonal blocks are unitriangular, so each entry is determined from shorter intervals with no polynomial division.",
    "compute": "Recover the known kernels through width 7 as a cross-check, then compute K exactly through b=10. Integrate each entry on [0,1] to check the linear coefficient; for connected cores, certify the sign on the whole interval by Bernstein subdivision or exact root isolation. If H(p/q)<0, take N=kp and E=k(q-p), doubling k until the exact beta integral is negative. Report the resulting strict partitions and independently certify them by the signed strict-chain sum. If no kernel is negative, distinguish the all-arm exclusion for these widths from the still-open general conjecture."
  }
}
