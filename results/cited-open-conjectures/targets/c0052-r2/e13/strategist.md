[
  {
    "idea": "Look for a narrow interval of block sizes where a defect-8 quartic loses two real roots. Test the ordered profiles (2n,3,4n+e) and their reversals, with e in {0,1}, n ≥ 10, and i = floor(N/2)−8.",
    "why": "Two blocks grow together, so the single-block estimate does not cover these families. Sampling widely spaced n could miss a collision followed by a return to four real roots. Here the entire integer parameter range can be tested without guessing separators.",
    "compute": "Use the truncated forest transfer with K = 8+(N mod 2). On each ray the block parities are fixed, so the binomial coefficient extractions give G_n(v) exactly in Q[n][v]. Isolate the real parameter roots of its leading coefficient and its nonidentically-zero principal subresultant coefficients with respect to v for (G_n,G_n′). Test one integer in every open cell containing an integer n ≥ 10, and test integer breakpoints separately.",
    "progress_signal": "A cell with a deficient squarefree Sturm count yields an explicit n: retain the least such integer, its ordered profile, the reconstructed P_i, and the whole-line Sturm count for squarefree(P_i). Full counts instead exclude all four infinite rays."
  },
  {
    "idea": "Test whether merging two separated pairs of singleton labels causes a collision that neither merger causes alone. Use multiplicity profiles (1 repeated a times, 2, 1 repeated b times, 2, 1 repeated c times).",
    "why": "If D is singleton insertion and B₂ is double-block insertion, the interaction between the two mergers contains (B₂−D²)D^b(B₂−D²). Changing b changes that interaction while the total size and number of mergers stay fixed. Both single-merger controls are actual profiles of the same size.",
    "compute": "Take N in {64,65}, a in {4,12,24}, b from 0 through 24, c=N−4−a−b, and i in {1,8,16}. Compute D^c B₂ D^b B₂ D^a x with D=yz∂x+xz∂y+xy∂z and B₂=(D²+E)/2, where E=x(y²+z²)∂x+y(x²+z²)∂y+z(x²+y²)∂z follows from the u² forest coefficient. Cache singleton iterates and Sturm-count each nonzero gamma row.",
    "progress_signal": "Confirm any deficit on the exact squarefree P_i. If all roots are real, isolate neighboring nonzero gamma roots and compare the smallest ratio of larger to smaller absolute value against both single-merger controls. A ratio closer to 1 identifies a spacing to extend, not a counterexample."
  },
  {
    "idea": "Search interior rows at the transition from a long run of size-2 blocks to a run of size-8 blocks, and in the reverse order. Test a in {16,32,64} size-2 blocks, b=1,…,16 size-8 blocks, and N/8 ≤ i ≤ N/3.",
    "why": "These segregated runs test two different growth regimes without alternating short cells or using artificial weights. A whole band of rows can be screened by moments: for a nonzero real-rooted row, C(q²)=(1−q)^d P_i((1+q)/(1−q)) satisfies C(s)/C(0)=∏(1−λs) with 0 ≤ λ ≤ 1, by reciprocal pairing.",
    "compute": "Keep the forest substitution modulo (y−z)^13; this is exact because B−C=(y−z)/(1+uA). All totals are even, so extracting x^(2i+1) and setting y=√(1+q), z=√(1−q) gives C(q²) through q^12. Compute m_k=−k[s^k]log(C(s)/C(0)) for k=1,…,6. Test the principal minors of both matrices (m_{j+k+1}) and (m_{j+k+1}−m_{j+k+2}) for j,k=0,1,2.",
    "progress_signal": "A negative principal minor is decisive: under real-rootedness these are Gram matrices with weights λ and λ(1−λ). Retain the exact determinant and profile, then reconstruct P_i and its squarefree Sturm count. Nonnegative minors alone do not certify a row; the existing evidence still favors the conjecture."
  }
]
