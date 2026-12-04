{
  "action": "team",
  "direction": null,
  "reason": "Pursue both directions for noncyclic monic cubics in three variables. A finite polynomial map of planes whose coordinate-ring extension has basis 1,w,w² supplies an exact polynomial-quotient certificate. This makes it possible to test noncoordinateness without guessing a completion.",
  "hypothesis": {
    "idea": "Run three tracks: prove rigidity of cubic generators; prove coordinateness when one base coordinate extends to coordinates on the source plane; search finite cubic maps outside that case for a critical point of the defining polynomial.",
    "why": "Write B=ℂ[x,y] and A=ℂ[s,t]=B[u], with u a trace-zero cubic generator. For w=a+bu+cu² with a,b,c∈B, the change-of-basis determinant from (1,u,u²) to (1,w,w²) is Norm(b−cu). If w also generates A, this norm is a unit, so b−cu is a unit in A and hence a nonzero scalar. Basis independence forces c=0. Thus changing the generator only translates and rescales it. In particular, if A=ℂ[x,u], the relation for u is the graph y=h(x,u), and rigidity transports its completion to every cubic generator.",
    "compute": "Formalize the determinant identity directly in the cubic basis. In parallel, enumerate low-degree plane maps (s,t)↦(g₁,g₂), retaining only those with a certified free basis 1,w,w² over ℂ[g₁,g₂]. Depress the relation to F=Z³+pZ+q. Test the exact equations 3Z²+p=0 and Z∇p+∇q=0 with F≠0. A solution together with the basis certificate suffices for the notP direction; failure to find one proves nothing beyond the tested maps."
  }
}
