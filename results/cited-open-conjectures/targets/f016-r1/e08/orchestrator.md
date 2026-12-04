{
  "action": "deepen",
  "reason": "Test higher-norm Heisenberg Cayley vectors in the vertex-generated lattice. Unlike a bounded norm scan, seven exact evaluations per residue class can decide an entire scaling ray.",
  "hypothesis": {
    "idea": "At N=3, test P_s=conv((B₀,0),(sB_w,1)), where B_w=conv(Gw) and s≥1. Start with w=(1−ω)(1,1,1), (1,1,0), and (1,1−ω,0). The first retains a noncentral stabilizer but changes the upper triangle's orientation; the others test sparse vectors with equal and unequal nonzero coordinate norms.",
    "why": "Write s=r+3n with r=1,2,3. At dilation m and height h the lattice congruence σ(x)≡m+(sσ(w)−1)h mod 3 is constant in n. The g-fixed slice grows by Minkowski addition of 3h B_w^g, whose vertices lie in the fixed congruence lattice: three times an orbit average has σ≡0. Thus mixed Ehrhart theory makes each fixed count polynomial in n, of degree at most six at the identity, two at noncentral elements, and zero at the nonidentity center.",
    "compute": "For n=0,…,6 count the points satisfying the congruence in (m−h)B₀^g+shB_w^g and sum over h. Apply the determinant convolution through q-degree 23. Interpolate the trivial numerator a+2z+6L and each of the four numerators a+2z−3L+9b_i separately; the minimum need not be polynomial. Decide negativity on integers n≥0 by exact root isolation. If a numerator is negative, independently recompute the fixed counts at that specific s and report the character and its multiplicity after division by 27."
  }
}
