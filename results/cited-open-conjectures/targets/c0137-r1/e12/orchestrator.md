{
  "action": "deepen",
  "reason": "The content-2 family remains the only common-substitution route to a counterexample. Earlier searches concentrated on two or three prime divisors. Four-prime bases are a fresh target, and an exact congruence can screen every relevant lift without factoring large substitutions.",
  "hypothesis": {
    "idea": "Test every odd squarefree u ≤ 30000 with at least four prime divisors. Write Φ_u(x)+Φ_{2u}(x)=2E(x²), strip the cyclotomics from E to get H, and test the base before its lifts.",
    "why": "For irreducible H and prime r, a split of H(x^r) requires a root α of H to equal β^r in Q(α). The minimal polynomial G of β then satisfies A_r(G)=H, where A_r(F)=Res_z(F(z),Y−z^r). Necessarily G≡H mod r, and A_r(G) mod r² depends only on G mod r: in the product over r-th roots of unity, the first-order correction is a sum of r equal terms after reduction. Thus A_r(H)≢H mod r² rules out the lift.",
    "compute": "Process u in increasing order. Factor H exactly, using the reciprocal trace variable to reduce the degree. If H splits, certify the pair (u,2u) by giving the stripped product 2H(x²). Otherwise apply the congruence for r=2 and every prime r dividing u. For each survivor, seek an exact monic G with A_r(G)=H; a congruence alone is not a hit. For r=2, G(x) then properly divides H(x²) at (u,2u). For odd r, G(x²) properly divides H(x^{2r}) at (ur,2ur). Give the divisor and quotient in the first successful case; both are noncyclotomic because H was stripped."
  }
}
