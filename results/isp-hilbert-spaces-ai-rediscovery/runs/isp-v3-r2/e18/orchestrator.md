{
  "action": "deepen",
  "direction": "P",
  "reason": "Look for an invariant kernel using positive operators. The inequality making the kernel invariant survives weak operator limits; the unresolved step is to make the limit both nonzero and noninjective. Neither Lean answer is established.",
  "hypothesis": {
    "idea": "Scale T to a strict contraction. For a unit vector u, put v_k=T^k u, G_n=∑_{k≥n} v_k⊗v_k* and R_{n,t}=(I+tG_n)⁻¹ for t>0. Seek fixed nonzero x,y and scales (n_j,t_j) with ⟨R_j x,x⟩→0 but inf_j ⟨R_j y,y⟩>0.",
    "why": "TG_nT*=G_{n+1}≤G_n and TT*≤I, so (I+tG_n)⁻¹ᐟ² T (I+tG_n)¹ᐟ² is a contraction. Hence T*R_jT≤R_j. Any weak operator cluster point R satisfies the same inequality. The two estimates put x in ker R and exclude y, so ker R is closed, nontrivial and T-invariant.",
    "compute": "Prove the kernel criterion in Lean, then test separation for the ternary W with u=1 and n=3^m. Truncating G_n before index N changes R_{n,t} in norm by at most t‖W‖^(2N)/(1−‖W‖²), giving a certified finite Gram-matrix test. The vanishing estimate needs one fixed non-cylinder x: every nonzero cylinder is already cyclic, and small eigenvalues on vectors that change with m do not establish a kernel."
  }
}
