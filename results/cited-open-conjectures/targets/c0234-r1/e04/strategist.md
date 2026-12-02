[
  {
    "idea": "Test (k,q)=(18,8) for a characteristic-two factorization obstruction: no degree-five factor pair may encode a 22-step circuit.",
    "why": "F₈ does not contain F₄, and half-length 11 is not obtained by doubling. This test constrains the full increment word, not a matching-profile ansatz. Form its alternating product M of shears I+htE₁₂ and I+htE₂₁. Theorem 3 gives closure exactly when M=I mod t¹¹. Since det M=1, det(M−I) forces tr M=A t²², where A is the nonzero product of all increments.",
    "compute": "Put x=t². Degree bounds and closure give M=[[d+A x¹¹,t¹¹B],[t¹¹C,d]], with d=1+x⁶D, deg D=4 and deg B=deg C=5. The determinant equation is BC=xD²+A(1+x⁶D). Scaling odd and even increments independently makes D and B monic: the product of the scales rescales x, and tenth powers permute F₈*, while reciprocal scales then normalize B. Enumerate the 7·8⁴=28,672 pairs (A,D). For every monic degree-five divisor B of the right side, set C to its quotient and peel the 22 shears from M in reverse order. Each shear coefficient is forced by cancellation of the leading term; require it nonzero and the final matrix to be I.",
    "progress_signal": "Record counts of degree-five divisors, matrices peeling to I, and the first failed peel for each rejection. Zero complete factorizations excludes every 22-BC; one complete factorization gives increments to replay under (1)."
  },
  {
    "idea": "Test (k,q)=(16,9) for an incompatible pair of endpoint increments: the linear closure equations may have solutions, but none with z=xy and xy≠0.",
    "why": "At half-length 10 there is an exact midpoint test. Let A=[[a,b],[c,d]] be the first ten alternating shears and H their increment product. Closure requires the second half to equal A⁻¹ mod t¹⁰. Its only degree-ten entry is the upper left, so it must be [[d+Jt¹⁰,−b],[−c,a−Ht¹⁰]]. Determinant one gives J(a−Ht¹⁰)=Hd; constant terms give J=H. Thus a−d=Ht¹⁰ is necessary. It is also sufficient: use the negatives of the first ten increments, in the same order, for the second half.",
    "compute": "Normalize h₂=h₃=1 by independent scaling of even and odd increments. Enumerate the 8⁶ interiors h₄,…,h₉ over F₉*. For each, leave x=h₁ and y=h₁₀ unknown. The coefficients of t²,t⁴,t⁶,t⁸ in a−d are affine-linear in x,y,z=xy; the constant and leading coefficients already agree. Solve the four linear equations, then intersect their solution space with z=xy≠0, retaining rank-deficient cases.",
    "progress_signal": "Tabulate interiors by linear-system rank, consistency, and number of intersections with z=xy≠0. A zero intersection total certifies no 20-BC; any intersection supplies the entire circuit without searching a second half."
  },
  {
    "idea": "Test whether the single-coordinate cover Λ₂₀,₅ → Λ₁₉,₅ loses every 24-BC because each projected circuit has nonzero displacement in coordinate 20.",
    "why": "Both levels have girth lower bound 24, so an exact displacement histogram distinguishes absence downstairs from failure to lift. At a fixed right vertex, (1) gives l′₂₀−l₂₀=(l′₀−l₀)r₁₈. Thus a projected BC lifts closed exactly when V=Σ(l′₀−l₀)r₁₈ is zero in F₅.",
    "compute": "Enumerate all projected 24-BCs through the zero edge, which suffices by edge transitivity. Remove that edge and split the remaining 23 steps into paths of lengths 12 and 11 from its opposite ends. Independent left/right color scalings normalize the first new color on each path to 1, leaving 4¹¹ and 4¹⁰ paths. Join on the full level-19 endpoint, reject equal predecessor colors, and tally V around every compatible join.",
    "progress_signal": "Publish the five exact bin counts. A nonempty histogram with an empty zero bin certifies the proposed lifting obstruction; an entirely empty histogram already excludes length 24 downstairs. A zero-bin witness instead gives equality at level 20 by replaying its lift."
  }
]
