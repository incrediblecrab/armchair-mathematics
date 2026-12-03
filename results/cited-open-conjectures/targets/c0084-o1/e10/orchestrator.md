{
  "action": "deepen",
  "reason": "Target affine C₂ at all coranks. Earlier searches there filtered starts by descent or by the presence of an old detector. The affine permutation rank criterion gives a way to remove both filters without imposing a top-length cutoff.",
  "hypothesis": {
    "idea": "Decide the corrected lookup statement for ordinary affine C₂ by an exact Presburger feasibility test. Take J empty and realize affine C₂ inside affine A₃ using s₀, s₁s₃, s₂. Bruhat order restricts under this folding; lengths and reflections must still be computed in C₂.",
    "why": "For a C₂ reflection family t_{α,k} with fixed root direction, the four window entries of t_{α,k}x are affine in the integer k with fixed residues modulo four. The affine rank inequalities then cut out an integer interval of allowed k for t_{α,k}x ≤ w. Summing its cardinality over the four positive root directions gives d_w(x), including downward edges.",
    "compute": "For i=1,…,4 and r=0,…,3, form the four values 1+floor((v(p)−r)/4) for i−3≤p≤i. The affine rank criterion for v≤w compares the sums of the largest j values for every j=1,…,4. With v=t_{α,k}x, replace each left-hand largest-j sum by inequalities for all j-element subsets to obtain the interval endpoints in k. Cross-check degrees against reduced-word deletion on small tops. Then solve for x≤z≤w with q_w(x)=0, q_w(z)>0 and no positive upward reflection neighbor of x. Verify any model by direct subword enumeration; claim exclusion only if every finite-part case is unsatisfiable."
  }
}
