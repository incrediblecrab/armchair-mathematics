{
  "action": "deepen",
  "direction": "notP",
  "reason": "The Vámos subset ranks are compatible with a pencil. Test a stronger condition that compares kernels at two distinct boundary points and applies regardless of pencil size or determinant multiplier.",
  "hypothesis": {
    "idea": "Write V(u,z)=a(u)z+b(u) and f=b/a. Any pencil for the cone should yield finite-rank polynomial Gram kernels K₁,…,K₈, with K₈ nonzero, satisfying (f(u)−f(v))K₈(u,v)=∑ⱼ₌₁⁷(uⱼ−vⱼ)Kⱼ(u,v). Test whether the Vámos polynomial precludes this identity.",
    "why": "For positive u, (u,−f(u)) is on the boundary. After common-kernel compression, write the PSD pencil coefficients as Aⱼ=BⱼᵀBⱼ. Choose a polynomial vector k(u) in the generic boundary kernel by clearing denominators. Pairing the pencil difference at u and v with k(v) and k(u) gives the identity with Kⱼ(u,v)=⟨Bⱼk(v),Bⱼk(u)⟩. Moving inward in the z direction makes the pencil definite, so B₈k is not identically zero.",
    "compute": "Prove the necessity lemma first. Then clear a(u)a(v) and use the five forbidden four-sets to derive exact constraints on the Gram factors along coordinate strata. Seek a constraint forcing K₈=0 in every degree; failure of a fixed-degree Gram search is not an obstruction to an arbitrary pencil."
  }
}
