{
  "reduction": "No Lean proof of either answer is established. This is the Abhyankar–Sathaye conjecture: n=1 follows from the vector-space dimension of the quotient, n=2 follows from the Abhyankar–Moh–Suzuki embedding theorem, and n=3 is already open over ℂ. There is an exact test in the first open case. Write A=ℂ[x,y,z] and assume A/(F)≅ℂ[u,v]. Then F is a coordinate iff there is a locally nilpotent derivation D of A with D(F)=1. A coordinate gives differentiation with respect to F; conversely, the slice theorem gives A=(ker D)[F] with ker D≅A/(F). The same reduction works in every dimension.",
  "extreme_profiles": "For k≥1, consider derivations D=Σaᵢ∂ᵢ with deg aᵢ≤k and D(F)=1. Let b_F(k) be the minimum, over these D, of the largest j≤k for which some Dʲ(xᵢ)≠0; set b_F(k)=k if there is no such D. A derivation is locally nilpotent iff its iterates kill every generator. Thus a coordinate has b_F(k) eventually constant, whereas a counterexample has b_F(k)=k for every k. There are two failure profiles: ∇F vanishes somewhere, necessarily off the smooth fiber F=0; or the partial derivatives generate the unit ideal but every D with D(F)=1 has a generator surviving all iterations. Arbitrarily long initial growth of slope one does not distinguish failure from success.",
  "families": [
    {
      "idea": "Realize an exact delayed plateau: for m≥2 take W=y+zxᵐ and F_m=x+W².",
      "why": "(F_m,W,z) is a coordinate system, yet the delay grows linearly with deg F_m=2m+2.",
      "compute": "D=∂ₓ−mzxᵐ⁻¹∂ᵧ fixes W,z and has D(F_m)=1. Its flow sends x to x+t and y to W−z(x+t)ᵐ, so its maximum time degree is m. For the lower bound, evaluate any locally nilpotent normalized flow at (0,0,1), obtaining X(t),Y(t),Z(t). Put w=Y+ZXᵐ; then X+w²=t and Z(0)=1. If w is constant, it is zero, so Y=−Ztᵐ. Otherwise deg X=2 deg w and deg Y=deg Z+2m deg w. In both cases deg Y≥m.",
      "progress_signal": "Exactly b_{F_m}(k)=min(k,m). Thus even a linear-length run of failed nilpotence tests relative to the input degree can occur for genuine coordinates."
    },
    {
      "idea": "Test whole bounded-degree presentation spaces rather than individual polynomials.",
      "why": "Let S_d consist of polynomial tuples (F,p,q,h) of degrees ≤d satisfying F(p)=0, q(p)=(u,v), and xᵢ−pᵢ(q)=Fhᵢ, where p is a triple and q a pair. These identities certify mutually inverse quotient maps, and every instance in dimension three occurs at some d.",
      "compute": "Project the incidence ∇F(c)=0 over S_d to test the critical-point obstruction. For the full test, project the coefficient equations deg aᵢ≤k, D(F)=1, Dᵏ(xᵢ)=0 for all i. Algebraically closed field quantifier elimination gives the exact constructible good locus G_{d,k}, not just its closure.",
      "progress_signal": "The dimension-three assertion is equivalent to: for every d, some k has G_{d,k}=S_d. Indeed these loci increase with k. Over uncountable ℂ, if they cover S_d, some locus contains a dense open in each irreducible component; induction on the dimension of the complement gives a uniform k. Thus delays unbounded at one fixed d would force a counterexample, unlike delays along the growing shear family."
    },
    {
      "idea": "Seek a terminating division process by changing the lifts q of the two quotient coordinates.",
      "why": "Division to every finite order is automatic. The useful target is termination for a single choice of lifts.",
      "compute": "For each ambient generator start with R=xᵢ. Compute c(u,v)=R(p), then replace R by (R−c(q))/F; the numerator lies in (F), so each step is exact. Vary q by adding multiples of F, which preserves its restriction to the zero fiber.",
      "progress_signal": "All three sequences reach zero for some lifts iff F is a coordinate. Termination expresses every xᵢ in ℂ[F,q₁,q₂]. Conversely, if F is a coordinate, a plane automorphism of its two complementary coordinates lifts the prescribed quotient coordinates and makes division terminate. A choice of lifts with a strictly decreasing nonnegative degree on nonzero remainders would therefore rule out both failure profiles."
    }
  ]
}
