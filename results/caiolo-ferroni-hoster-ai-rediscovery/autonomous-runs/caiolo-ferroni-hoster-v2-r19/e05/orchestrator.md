{
  "action": "extremes",
  "reason": "The projective examples suggest looking for a collision of negative roots. A two-field geometry gives a controlled deformation of pure PG: it changes flats in several ranks at once, yet the exact recurrence needs only two dimension indices.",
  "hypothesis": {
    "idea": "Set Q=s^m for a prime power s. In PG(a+b−1,Q), project onto the first a coordinates and retain exactly the points whose projection is zero or lies in the standard subgeometry PG(a−1,s). At m=1 this is pure PG; increasing m makes the fibers dense without making the projected geometry denser. Test whether this separates a pair of roots into the complex plane.",
    "why": "Every flat is specified by its projected span (the Q-extension of an s-subspace of dimension i), its intersection with the projection kernel (dimension j), and a linear map from the projected span into the kernel modulo that intersection. Its rank is i+j. Thus field disparity can be tested without enumerating points, even when Q is very large.",
    "compute": "From type (i,j), the number of upper flats of type (u,v) is Gaussian(a−i,u−i;s) Gaussian(b−j,v−j;Q) Q^((u−i)(b−v)), where Gaussian(n,k;q) is the Gaussian binomial. Use these multiplicities in QH*=R. Start with s=2, all splits a+b=9,11,13 with a,b≥2, and m=1,2,4,8,16. Apply squarefree Sturm counts to Γ. For the closest root pair, fix s,a,b and examine the symbolic large-Q splitting; certify any predicted failure at an explicit finite Q=2^m."
  }
}
