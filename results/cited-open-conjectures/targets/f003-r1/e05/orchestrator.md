{
  "action": "deepen",
  "reason": "Target all composite twists of PSL₂(q) at cycle length one. Its doubly transitive action gives a test for the original twist α, avoiding the invalid inference from a collision for αᵏ. Every length-one collision then lifts to all cycle lengths.",
  "hypothesis": {
    "idea": "For T = PSL₂(q) simple and α ∈ PΓL₂(q) of composite order, the class C = αᵀ is never latin. Use the projective-line action first, then treat the cases it cannot detect.",
    "why": "Put J = T⟨α⟩ and H = C_J(α). Latinity would make C a transversal to H, so in ℂ[J] the product of the sums of C and H equals the sum of J. On the nontrivial irreducible constituent of the projective-line permutation representation, the class sum acts by a scalar proportional to |Fix(α)|−1. The H-sum is nonzero there exactly when H is intransitive. Thus latinity requires either exactly one fixed point or a transitive centralizer.",
    "compute": "Let f be the order of the field part and classify by αᶠ: identity, split semisimple, nonsplit semisimple, or unipotent. Start with nonidentity split semisimple: H preserves its eigenline pair, while α fixes zero or two points, giving an immediate exclusion. For the other cases, determine H-orbits exactly. Where the character test is silent, use the invariant torus or root group to seek explicit a,b,h ∈ T with h ≠ 1, α(h)=h and aα(a)⁻¹=bhb⁻¹. Record unresolved families separately; passing the test is not evidence of latinity."
  }
}
