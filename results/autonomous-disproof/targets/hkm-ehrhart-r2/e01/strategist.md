[
  {
    "idea": "Test (i) for a collision at the midpoint in nearly balanced bipartite graphs K_(a,b), with 4 ≤ a ≤ 36 and b in {a+1, a+3, a+5}.",
    "why": "Both parts exceed the paper's proved range. The dimension d=a+b−1 is even, so a midpoint root is not forced by symmetry. A single sign can certify that a pair has left R.",
    "compute": "Let B_j(s,h) count integer j-vectors with l1 norm at most s and coordinate sum h. Compute it by B_j(s,h)=Σ_{q=−s}^s B_{j−1}(s−|q|,h−q), starting with B_0(s,h)=1[h=0]. Then H(s)=Σ_h B_a(s,h)B_b(s,−h): the two blocks have opposite sums, and their signed units can be paired into edges after padding the shorter block with cancelling pairs. By reciprocity, interpolate H(s)=Q((2s+1)^2) from s=0,...,d/2.",
    "progress_signal": "Report a,b and the exact value Q(0) if it is negative: H(−1/2)<0<H(0) certifies a real root strictly between −1/2 and 0. If that sign never fails, count the roots of Q in (−∞,0] by Sturm with multiplicities; fewer than deg Q also disproves (i)."
  },
  {
    "idea": "Test (i) for an off-center collision in a complete graph with a matching deleted: type (2 repeated r times, 1 repeated N−2r times), for N in {16,17,32,33,64,65} and 1 ≤ r ≤ floor(N/2).",
    "why": "At fixed N the Ehrhart polynomial varies linearly with r. This lets one scan the entire perturbation from a complete graph to a deleted perfect or near-perfect matching, rather than guessing which deletion first causes a collision.",
    "compute": "Set d=N−1. Using the type-A and cross-polytope polynomials A_d,C_d of Examples 3.5 and 3.3, the exact polynomial is H=A_d+(r/2)(C_(d−2)−C_d). Indeed, at total positive mass h≤s a missing pair excludes points with opposite signs there and remaining l1 norm at most 2h−s−1. Two pairs cannot both violate the bound. Summing over h and the two signs gives lost Ehrhart series 2t(1+t)^(d−2)/(1−t)^(d+1) per pair.",
    "progress_signal": "Form F(y)=i^(−d)H(−1/2+iy). Scan rational y=j/8, 0≤j≤8N, for F′(y)^2−F(y)F″(y)<0. The tuple (N,r,y) and that exact negative value certify failure of (i), since every real-rooted polynomial satisfies the opposite inequality. A clean grid alone is inconclusive; use Sturm counts on the remaining cases."
  },
  {
    "idea": "Test (ii) for (b,m,m) versus (b−1,m,m), with 3 ≤ m ≤ 14 and m ≤ b ≤ m+6. Look first for the child's outermost root overtaking the parent's.",
    "why": "Example 4.11 exhibits exactly that reversal when deleting a singleton, which is not a legal counterexample. Enlarging that part to a tie or a strict largest part tests whether the reversal survives a deletion actually covered by (ii).",
    "compute": "For a type λ on N vertices let D_j(p,q)=[u^p v^q](1+u/(1−u)+v/(1−v))^j count block vectors with positive mass p and negative mass q. Start with H_(K_N)(s). For each part a subtract Σ D_a(p,q)D_(N−a)(h−p,h−q) over 0≤p,q≤h≤s and p+q>s. This counts precisely the excluded points: an overloaded part needs p+q−h two-edge detours, and two parts cannot both be overloaded. Interpolate each H and rotate it to F(y)=i^(−deg H)H(−1/2+iy).",
    "progress_signal": "Find a rational cut t where the parent's number of roots above t minus the child's is outside {0,1}. Report (b,m,m), t, and both exact Sturm counts with multiplicities. Checking that each total real-root count equals its degree then certifies failure of (ii) even though both polynomials satisfy (i)."
  }
]
