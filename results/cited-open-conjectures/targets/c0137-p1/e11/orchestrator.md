{
  "action": "deepen",
  "reason": "Target all remaining equal-totient sextics at once. The two-order separation argument works independently at each conjugate because the two cyclotomic values have equal magnitude there. This gives a common cutoff without enumerating sextics or isolating their roots.",
  "hypothesis": {
    "idea": "No distinct equal-totient sum has a monic irreducible nonreciprocal sextic factor F, of either constant 1 or 2.",
    "why": "Let D be the common totient, L=lcm(n,m), and A=max(A_n,A_m) with A_t as in the log. For each root α of F, take w=α inside the unit disk and w=1/α otherwise. Equal degrees and reciprocity give |Φ_n(w)|=|Φ_m(w)|. Primitive roots of the two orders are separated by at least 4/L, so one order has every primitive root at distance at least 2/L from w. Partial fractions bound the common value below by 2/(LA). Multiplying over all six roots and using |Res(F,Φ_n)|≤64 gives M(F)^D≤(LA)^6. Smyth's nonreciprocal Mahler-measure bound gives M(F)≥1.3247…>2^(2/5).",
    "compute": "First certify 2D/5>6 log₂(LA) for D≥2048 using the logged bounds: split at 5760, 92160 and 2^19, with ω(t)≤5,6,7 on the first three intervals and the s=D^(1/3) bound thereafter. For 342≤D<2048 enumerate equal-totient pairs. Compute B_t=(x^t−1)/Φ_t and C=max(Σ coeff(B_n)²,Σ coeff(B_m)²). Parseval on the t-th roots gives A_t≤‖B_t‖₂, since B_t vanishes at nonprimitive roots and |B_t(ζ)|=t/|Φ′_t(ζ)| at primitive ones. Discard a pair exactly when the sufficient inequality 2^(2D)≥L^30 C^15 holds. Factor only the surviving sums over Q, strip cyclotomics with multiplicity, and return either an explicit split multiplied back or the survivor counts and exact exclusions."
  }
}
