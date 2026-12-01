{
  "action": "deepen",
  "reason": "The projective-deletion tests varied eight patterns in a rank-three quotient. Moving to a binary rank-four quotient makes it feasible to test every spanning point pattern, not just complements of selected hyperplanes. The same computation can reach higher ranks without enumerating the full lattice.",
  "hypothesis": {
    "idea": "Let Q=F₂⁴, D=F₂ᵈ, and S be any spanning subset of Q\\{0}. Take the binary matroid with columns (v,s) for every v in D and s in S. Also test the variant adjoining all columns (v,0) with v nonzero. Search for a nonreal pair as S and d vary.",
    "why": "Changing S can alter line and plane incidences independently. There are only 2¹⁵ supports before symmetry reduction, and the lift preserves those incidence differences while raising the matroid rank to d+4.",
    "compute": "Enumerate spanning S up to GL(4,2), initially for 0≤d≤20. A flat span W has type (b,U), where b=dim(W∩D) and U is its projection to Q. Keep U spanned by S∩U; for U=0 allow only b=0 unless the kernel columns were adjoined. Inside a flat of type (b,U), the number of subflats of admissible type (a,T), T≤U, is the Gaussian binomial [b choose a]₂ times 2^((b−a)dim T). Use these counts for exact flag recursion and complementary Γ coefficients. For any apparent failure, publish S as four-bit vectors, d, and the kernel-column choice; independently recompute H*=K⁻¹V and certify by Sturm that the square-free Γ has fewer real roots than its degree. A repeated negative root does not count."
  }
}
