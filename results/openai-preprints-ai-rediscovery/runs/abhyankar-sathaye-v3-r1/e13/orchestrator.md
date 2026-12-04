{
  "action": "team",
  "direction": null,
  "reason": "Pursue both directions in dimension four with ambient weights (+1,+1,−1,−1). This is the first sign pattern with no unique positive or negative variable to force a shared axis. It also permits an exact quotient test before attempting either rectification or a noncoordinate obstruction.",
  "hypothesis": {
    "idea": "Use graded presentations onto ℂ[u,v,t] of weights (+1,+1,−1). Put a=ut and b=vt. The two positive generators map to fᵢ(a,b)/t with fᵢ∈(a,b), and the negative generators to t pⱼ(a,b).",
    "why": "Surjectivity is equivalent to three identities in ℂ[a,b]: ℂ[fᵢpⱼ]=ℂ[a,b], (f₁,f₂)=(a,b), and (p₁,p₂)=(1). The first recovers the invariant ring; the other two recover u,v and t. Necessity follows by taking the weight 0,+1,−1 parts of preimages. A surjective presentation has a principal height-one kernel, so its generator F has a certified polynomial quotient.",
    "compute": "1. Formalize the three-identity test and extract explicit preimages of u,v,t from its certificates. 2. For P, seek degree-lowering ambient changes on the four generators, starting when one pⱼ is affine linear; a Bézout operation in ℂ[a,b] must be lifted to an actual ambient automorphism. 3. For notP, enumerate low-degree presentations passing the exact test, implicitize F, and examine F=1. A nonconstant element fixed by every locally nilpotent derivation of that fiber would rule out F being a coordinate; testing only selected derivations does not suffice."
  }
}
