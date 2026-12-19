{
  "action": "deepen",
  "reason": "The four sporadic groups screened so far admit a test that scales to all 26, including their outer twists. Ordinary character tables can certify a failed latin row without enumerating the conjugacy class or building a quandle table.",
  "hypothesis": {
    "idea": "Every nonidentity automorphism α of a sporadic simple group T fails the length-one latin test. Look for a nonidentity element of C⁻¹C in H, where J=⟨T,α⟩, C=αᵀ=αᴶ and H=C_J(α).",
    "why": "If c₁⁻¹c₂=h≠1 lies in H, then c₁ and c₂ occupy the same coset of H, contradicting transversality. There is no need to identify h individually: if p divides |H∩T| and C⁻¹C contains every order-p class in T, Cauchy's theorem supplies the collision. Each certified length-one failure lifts to every factor-cycle length for that twist.",
    "compute": "Scan the ordinary tables of T and Aut(T), using the outer table only for outer classes. Apply the existing conjugate-power test first. For survivors compute the exact class coefficient k(h)=(|C|²/|J|)Σχ |χ(α)|²χ(h⁻¹)/χ(1), which counts pairs with c₁⁻¹c₂=h. Test nonidentity powers of α in T, then each prime p dividing |H|/[J:T] for positivity on every order-p class in T. For remaining cases use power maps: if bᵐ is conjugate to α, every power of b has a representative in H. Record the table and class labels and the positive integer coefficients for each exclusion; report any unresolved classes explicitly rather than treating a failed obstruction as evidence of latinity."
  }
}
