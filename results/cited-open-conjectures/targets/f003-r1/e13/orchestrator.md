{
  "action": "deepen",
  "reason": "Power maps can certify that a collision target centralizes the original twist, even when a collision for a proper power would not lift. This makes the remaining J₃, Fi₂₃, J₄ and Ru cases testable from ordinary character tables alone.",
  "hypothesis": {
    "idea": "Every remaining mixed-order class C=sᴶ in these four sporadic cases has a collision target among the powers of a cyclic overgroup of s, including ⟨s⟩ itself.",
    "why": "If a power map sends D to C, choose d∈D with dᵃ=s. Every h=dᵇ then centralizes s. This search includes every prime-order target in C_J(s) whose order is coprime to |s|, since two commuting elements of coprime orders generate a cyclic group.",
    "compute": "For each remaining class in J=⟨T,s⟩, enumerate those root classes D and their nonidentity power classes hᴶ. Compute k_C(h)=|C|²/|J|·Σχ |χ(s)|²χ(h⁻¹)/χ(1) exactly over Irr(J). A positive value counts pairs c,c′∈C with c⁻¹c′=h, certifying equal row outputs for s. Record (J,C,D,a,b,hᴶ,k_C(h)) for the first collision per class. List any survivors explicitly: zero on all cyclic targets does not establish latinity."
  }
}
