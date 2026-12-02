{
  "action": "swarm",
  "reason": "Rank 5 gives a cheap exact test: for a reciprocal quartic with coefficients (a,b,c,b,a), all zeros are nonpositive real iff both roots of a y²+b y+c−2a are ≤−2, using y=x+1/x. This makes it practical to search several families before committing to one.",
  "hypothesis": {
    "idea": "Search for a failure in matroids with uneven flat sizes. Vary block sizes independently in nested matroids and truncations of direct sums of uniform matroids; separately test graphic matroids of clique-sums and restrictions of finite projective geometries.",
    "why": "These families allow the number of flats at one rank and the intervals above those flats to change at different rates. At rank 5, a negative discriminant b²−4a(c−2a) would already certify failure, without approximating any zeros.",
    "compute": "For each top t, compute h(s)=H*_{st} downwards from h(t)=1 by h(s)=(-x)^d−Σ_{s<u≤t}(-1)^e(1+x+⋯+x^e)h(u), where d=r(t)−r(s) and e=r(u)−r(s). This follows by clearing the incidence inverse using χ^rev=μ^rev·ζ. Group equivalent flats with exact multiplicities. Apply the quartic test at rank 5 and square-free Sturm counts at higher ranks. Recompute any hit directly from the Möbius and reduced-kernel definitions, retaining the matroid parameters, exact polynomial, and root certificate."
  }
}
