{
  "action": "deepen",
  "direction": "bound",
  "reason": "Target the first open dimension, n=3, under a hypothesis independent of slice degree: the transported derivation fixes two members of an ambient coordinate system. A proof would force every threefold counterexample to lack such a pair.",
  "hypothesis": {
    "idea": "Write R=B[x,y] with B=ℂ[u,v] fixed by D, and let s=e(w). Construct a single h with ker D=B[h], rather than searching for generators up to a degree cutoff.",
    "why": "Put p=D(x), q=D(y). The B[t]-automorphism exp(tD) has Jacobian determinant 1, so p_x+q_y=0. Integrate h_x=−q and h_y=p. Then D(h)=0 and J(s,h)=D(s)=1. In particular h stays nonconstant in x,y modulo every irreducible of B.",
    "compute": "First isolate the field step over K=Frac(B): use one-dimensional cancellation to write K[x,y]=K[z,s] with D(z)=0. Then h∈K[z], and 1=J(s,h)=h′(z)J(s,z) forces h to be linear in z. Next formalize denominator descent: if f∈ker D has a minimal-denominator expression F(h)/b, an irreducible π dividing b gives F(h)=0 modulo π. Since h modulo π is transcendental over Frac(B/(π)), every coefficient of F is divisible by π, a contradiction. This yields ker D=B[h] without assuming the general cancellation statement."
  }
}
