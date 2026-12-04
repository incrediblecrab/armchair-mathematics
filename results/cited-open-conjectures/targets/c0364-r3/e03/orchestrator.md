{
  "action": "extremes",
  "reason": "The 33,162 collinear triples are the cheapest unexplored cases. Three collinear tableaux need not span the whole polytope, but affine dimension gives a decisive test without having to classify fractional endpoints.",
  "hypothesis": {
    "idea": "Seek a base-3 polytope of dimension at least three, or a two-dimensional one whose middle tableau lies in its relative interior.",
    "why": "Write L(M)=c(M). LR stretching is polynomial, so Ehrhart theory gives deg L=dim P and L(0)=1. Dimension one therefore forces L(M)=2M+1. In dimension two, quadratic interpolation and reciprocity give L(2)=6+L(-1)=6+#(relint(P)∩Z^N). For three collinear tableaux, an interior lattice point exists exactly when the middle tableau is interior. Thus that single test distinguishes a counterexample at M=2 from the quadratic formula at every stretch.",
    "compute": "Starting with the three tableaux, use exact rational LP to find feasible points outside their current affine span or certify none exist. In dimension two, test the middle tableau for relative interior and independently enumerate c(2) for any hit. If four affinely independent feasible points are found, clear their denominators by q. Their k-fold sums after scaling by q give at least binom(k+3,3) distinct tableaux at M=kq; choose k with binom(k+3,3)>binom(kq+2,2). Retain the triple, its complete base enumeration, and the four rational witnesses. If the bounded cases yield no hit, apply the same test to their simultaneous conjugates outside the searched rank range."
  }
}
