[
  {
    "idea": "Look for an idempotent supported on a few symmetry orbits in a composite-order graph-automorphism class of T = PSL₃(3) or PSL₃(4).",
    "why": "Inverse transpose exchanges points and lines, so these twists are not covered by the PSL₂ projective-line argument. Their entire latin row can be tested using 3-by-3 matrices, without constructing the quandle table.",
    "compute": "Write τ(g) = g⁻ᵀ. Enumerate projective matrices A up to the congruence action A ↦ tAtᵀ of T, keeping Aτ of composite order. On its congruence orbit C the operation is B*D = D B⁻ᵀ Dᵀ. Hash every entry of the row B ↦ B A⁻ᵀ Bᵀ; transitivity makes this one row decisive. On a survivor, take the twelve smallest orbits of size at most 32 under the congruence stabilizer of A. Precompute products of their orbit sums and test integer combinations of at most three sums with coefficients in {−2,−1,1,2} and weighted sum zero.",
    "progress_signal": "Two distinct matrices with the same row entry exclude the whole class. A bijective row gives a latin candidate even if the bounded coefficient search fails. For a hit, emit the full table and recompute every coefficient of u² from it."
  },
  {
    "idea": "Test composite-order sporadic classes not fused to any distinct coprime power, starting with J₂, J₃, HS, McL and their outer cosets.",
    "why": "Power fusion immediately produces a commuting conjugate. For classes that escape it, cyclic overgroups expose additional elements of the centralizer using only ordinary character tables. This tests more than the previously scanned Mathieu centralizers without enumerating large conjugacy classes.",
    "compute": "Use J = T for an inner class C and J = ⟨T,c⟩ for an outer representative c. For each class D compute the exact class-multiplication coefficient N_D: the number of pairs b,d in C with b⁻¹d equal to one fixed element of D. Use power maps to mark every nonidentity D containing a power of some z for which another power lies in C. A marked D with N_D > 0 excludes C. For survivors, fuse the classes of H = C_J(c) into J and compute K = Σ_{D≠1} |H∩D| N_D.",
    "progress_signal": "K counts ordered pairs of distinct columns with equal output at c, so K = 0 certifies the full latin row and K > 0 excludes it. Passing just the power-map screen is not a latin certificate. Send only K = 0 classes to the signed-support test."
  },
  {
    "idea": "Search independently of ambient order for the smallest possible signed witness, u = e_p + e_q − e_r − e_s on four distinct points.",
    "why": "Norm two is impossible because a mixed product of distinct points in a latin quandle equals neither input. At norm four, coefficient balance becomes an eight-entry multiset identity, so one can test the support pattern before guessing a group or a table size.",
    "compute": "Match the eight ordered opposite-sign products bijectively to the multiset [p*q,q*p,r*s,s*r,r,r,s,s]. This is exactly u² = u after cancelling diagonal terms. Enumerate at most 8! matchings, pruning by row and column cancellation and by right distributivity on triples of support points. On any certified latin table, fix r by transitivity and vary s: the unique solutions to r*x=s, x*r=s, s*x=r and x*s=r must all lie in {p,q}, since each negative output needs two mixed contributions. If these divisions give one point, enumerate the spare positive point; if they give two, the vector is determined.",
    "progress_signal": "If every matching forces two distinct inputs equal, that excludes this signed pattern at every order. A consistent partial pattern is not a witness. Acceptance requires a full finite latin table and an integer table-square with coefficients +1,+1,−1,−1 at p,q,r,s and zero everywhere else."
  }
]
