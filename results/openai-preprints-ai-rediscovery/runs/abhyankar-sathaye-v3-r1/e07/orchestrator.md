{
  "action": "team",
  "direction": null,
  "reason": "Pursue both directions for F=b(x)+Σaᵢ(x)yᵢ. The common zero locus Z of the coefficients controls every fiber, giving an obstruction that irreducibility does not detect.",
  "hypothesis": {
    "idea": "Positive: rule out finite nonempty Z under the quotient hypothesis. Independently, formalize completion for two coefficients when Z is empty. Negative: search positive-dimensional Z for a certified polynomial zero fiber and a nonzero fiber with different compactly supported Euler characteristic.",
    "why": "Writing Z_c=Z∩{b=c}, the fiber over x is affine (r−1)-space off Z, affine r-space on Z_c, and empty otherwise. Thus χ_c(F=c)−χ_c(F=0)=χ_c(Z_c)−χ_c(Z_0). A coordinate cannot have this difference nonzero.",
    "compute": "First prove the finite-field count #Z=q·#Z_0 when F=0 is affine space. For finite nonempty Z, spread out the quotient certificate and Z, then take a splitting extension with q>#Z. For empty Z and two coefficients, use Bézout ua₁+va₂=1 to complete the coefficient row by (−v,u). For the negative search, require explicit mutually inverse quotient maps before testing Euler characteristics."
  }
}
