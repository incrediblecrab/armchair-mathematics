{
  "action": "extremes",
  "reason": "The last round excluded increasing the field size with one sparse affine layer. Add a second sparse layer so that two gamma roots can remain on the same finite scale. Their limiting discriminant is a sharper target than another field-size sweep.",
  "hypothesis": {
    "idea": "Let Q=2^m and take all projective points of D={(u,0,0):u∈F_Q^k}. Adjoin (t,1,0) for t∈T, then (a,0,1) and (b,1,1) for a∈A and b∈B, where A,B,T⊆F₂^k and A+B⊆T. Vary T from the sumset to the whole binary space. This changes first-layer density while keeping the second layer fixed.",
    "why": "Writing J for the first two layers together, D is a modular hyperplane of J and J is a modular hyperplane of the full matroid: every difference of two outer affine points represents a point of J. Thus the infinity/affine recurrence can be applied twice without assuming that flats of the same rank have identical intervals.",
    "compute": "For each modular hyperplane J use H*_M=(1+x)sH*_J+xΣ_{0<F<J} m(F)H*_[0,F]H*_[F,J], where s counts outside points and m(F) counts distinct joins F∨p with p outside J. Start with k=3,4 and pairs A,B up to affine symmetry. Compute the fixed-t limit of G(t)/G(0) as Q grows and test its quadratic discriminant; if it stays positive, also test the roots on the t=Qv scale. A limiting failure is only a locator: specialize to an explicit finite m, recompute by incidence inversion, and certify failure by an exact squarefree Sturm count."
  }
}
